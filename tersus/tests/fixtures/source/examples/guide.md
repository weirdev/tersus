Only annotated fences run. This unannotated sketch isn't a program:

```tersus
// test: run-eq
...
```

```tersus test:run-eq
// stdout: 42
return 6 * 7;
```

```tersus test:check-fail
// error: expected I64, got Bool
fn wrong() -> I64 { return true; };
return wrong();
```
