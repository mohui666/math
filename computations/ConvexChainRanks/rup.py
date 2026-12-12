"""Replay the positive-hint LRAT fragment. Reject any unsupported derivation."""

def validate(clauses, trace):
    db = dict(enumerate(clauses, 1))
    additions = 0
    last = len(db)
    with trace.open(encoding='ascii') as file:
        for number, line in enumerate(file, 1):
            fields = line.split()
            if not fields or fields[0] == 'c':
                continue
            if fields[1] == 'd':
                assert fields[-1] == '0'
                for tag in fields[2:-1]:
                    db.pop(int(tag), None)
                continue
            fields = list(map(int, fields))
            ident = fields[0]
            assert ident > last and fields[-1] == 0
            last = ident
            cut = fields.index(0)
            new = fields[1:cut]
            hints = fields[cut+1:-1]
            assert hints and min(hints) > 0, ('expected a RUP trace', number)
            false = set(new)
            assert all(-v not in false for v in false)
            conflict = False
            for idx in hints:
                remaining = [v for v in db[idx] if v not in false]
                if not remaining:
                    conflict = True
                    break
                assert len(remaining) == 1, ('non-unit hint', number, idx)
                v = remaining[0]
                assert -v not in false
                false.add(-v)
            assert conflict, ('missing conflict', number)
            db[ident] = new
            additions += 1
            if not new:
                print(f'RUP replay reached the empty clause in {additions} additions.', flush=True)
                return
    raise ValueError('No checked empty clause')
