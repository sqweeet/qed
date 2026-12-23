use qed::prover::linear::Rat;

#[test]
fn rational_rounding_handles_full_precision_bounds() {
    let min = i128::MIN;
    let max = i128::MAX;
    for n in [min, min + 1, min + 2, -3, -2, -1, 0, 1, 2, 3, max - 2, max - 1, max] {
        for d in [1, 2, 3, 5, 1 << 63, max - 1, max] {
            let x = Rat::new(n, d).unwrap();
            let floor = n.div_euclid(d);
            let ceil = floor + i128::from(n.rem_euclid(d) != 0);
            assert_eq!((x.floor_i128(), x.ceil_i128()), (floor, ceil), "{n}/{d}");
        }
    }
    assert!(Rat::new(min, -1).is_none());
    assert!(Rat::new(0, 0).is_none());
    assert!(Rat::from_int(max).add(Rat::from_int(1)).is_none());
    assert!(Rat::from_int(min).neg().is_none());
}
