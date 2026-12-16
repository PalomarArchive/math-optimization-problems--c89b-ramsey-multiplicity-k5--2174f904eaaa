module

public import RamseyK5.UltraT6

@[expose] public section

namespace C89bRamseyK5

def COMP_ADJ64 : Nat := 9205322385119247870
def MASK64 : Nat := 18446744073709551615
def MASK72 : Nat := 4722366482869645213695
def MASK80 : Nat := 1208925819614629174706175

def packAdj64 (g : Nat) : Nat :=
  let e01 := Nat.land g 1
  let e02 := Nat.land (Nat.shiftRight g 1) 1
  let e12 := Nat.land (Nat.shiftRight g 2) 1
  let e03 := Nat.land (Nat.shiftRight g 3) 1
  let e13 := Nat.land (Nat.shiftRight g 4) 1
  let e23 := Nat.land (Nat.shiftRight g 5) 1
  let e04 := Nat.land (Nat.shiftRight g 6) 1
  let e14 := Nat.land (Nat.shiftRight g 7) 1
  let e24 := Nat.land (Nat.shiftRight g 8) 1
  let e34 := Nat.land (Nat.shiftRight g 9) 1
  let e05 := Nat.land (Nat.shiftRight g 10) 1
  let e15 := Nat.land (Nat.shiftRight g 11) 1
  let e25 := Nat.land (Nat.shiftRight g 12) 1
  let e35 := Nat.land (Nat.shiftRight g 13) 1
  let e45 := Nat.land (Nat.shiftRight g 14) 1
  let e06 := Nat.land (Nat.shiftRight g 15) 1
  let e16 := Nat.land (Nat.shiftRight g 16) 1
  let e26 := Nat.land (Nat.shiftRight g 17) 1
  let e36 := Nat.land (Nat.shiftRight g 18) 1
  let e46 := Nat.land (Nat.shiftRight g 19) 1
  let e56 := Nat.land (Nat.shiftRight g 20) 1
  let e07 := Nat.land (Nat.shiftRight g 21) 1
  let e17 := Nat.land (Nat.shiftRight g 22) 1
  let e27 := Nat.land (Nat.shiftRight g 23) 1
  let e37 := Nat.land (Nat.shiftRight g 24) 1
  let e47 := Nat.land (Nat.shiftRight g 25) 1
  let e57 := Nat.land (Nat.shiftRight g 26) 1
  let e67 := Nat.land (Nat.shiftRight g 27) 1
  let r0 := Nat.add (Nat.mul 2 e01) (Nat.add (Nat.mul 4 e02) (Nat.add (Nat.mul 8 e03) (Nat.add (Nat.mul 16 e04) (Nat.add (Nat.mul 32 e05) (Nat.add (Nat.mul 64 e06) (Nat.mul 128 e07))))))
  let r1 := Nat.add e01 (Nat.add (Nat.mul 4 e12) (Nat.add (Nat.mul 8 e13) (Nat.add (Nat.mul 16 e14) (Nat.add (Nat.mul 32 e15) (Nat.add (Nat.mul 64 e16) (Nat.mul 128 e17))))))
  let r2 := Nat.add e02 (Nat.add (Nat.mul 2 e12) (Nat.add (Nat.mul 8 e23) (Nat.add (Nat.mul 16 e24) (Nat.add (Nat.mul 32 e25) (Nat.add (Nat.mul 64 e26) (Nat.mul 128 e27))))))
  let r3 := Nat.add e03 (Nat.add (Nat.mul 2 e13) (Nat.add (Nat.mul 4 e23) (Nat.add (Nat.mul 16 e34) (Nat.add (Nat.mul 32 e35) (Nat.add (Nat.mul 64 e36) (Nat.mul 128 e37))))))
  let r4 := Nat.add e04 (Nat.add (Nat.mul 2 e14) (Nat.add (Nat.mul 4 e24) (Nat.add (Nat.mul 8 e34) (Nat.add (Nat.mul 32 e45) (Nat.add (Nat.mul 64 e46) (Nat.mul 128 e47))))))
  let r5 := Nat.add e05 (Nat.add (Nat.mul 2 e15) (Nat.add (Nat.mul 4 e25) (Nat.add (Nat.mul 8 e35) (Nat.add (Nat.mul 16 e45) (Nat.add (Nat.mul 64 e56) (Nat.mul 128 e57))))))
  let r6 := Nat.add e06 (Nat.add (Nat.mul 2 e16) (Nat.add (Nat.mul 4 e26) (Nat.add (Nat.mul 8 e36) (Nat.add (Nat.mul 16 e46) (Nat.add (Nat.mul 32 e56) (Nat.mul 128 e67))))))
  let r7 := Nat.add e07 (Nat.add (Nat.mul 2 e17) (Nat.add (Nat.mul 4 e27) (Nat.add (Nat.mul 8 e37) (Nat.add (Nat.mul 16 e47) (Nat.add (Nat.mul 32 e57) (Nat.mul 64 e67))))))
  Nat.add r0 (Nat.add (Nat.shiftLeft r1 8) (Nat.add (Nat.shiftLeft r2 16) (Nat.add (Nat.shiftLeft r3 24) (Nat.add (Nat.shiftLeft r4 32) (Nat.add (Nat.shiftLeft r5 40) (Nat.add (Nat.shiftLeft r6 48) (Nat.shiftLeft r7 56)))))))

def k5LoopP (g acc : Nat) : List Nat → Nat
  | [] => acc
  | m :: ms =>
    let x := Nat.land g m
    if Nat.beq x 0 then k5LoopP g (Nat.add acc 1) ms
    else if Nat.beq x m then k5LoopP g (Nat.add acc 1) ms
    else k5LoopP g acc ms

@[inline] def pick4 (s0 s1 s2 s3 idx : Nat) : Nat :=
  match idx with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3

@[inline] def pick6 (s0 s1 s2 s3 s4 s5 k : Nat) : Nat :=
  match k with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5

@[inline] def evalT4OneP (t4CanonP lut42P : Nat) (q4SymRow : Nat → Nat → Nat)
    (s0 s1 s2 s3 m4 r1 r2 r3 rr0 rr1 rr2 rr3 : Nat) : Nat × Nat :=
  let code := Nat.land (Nat.shiftRight t4CanonP (Nat.mul m4 11)) 2047
  let τ := Nat.land code 7
  if Nat.blt τ 7 then
    let t0 := pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 3) 3)
    let t1 := pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 5) 3)
    let t2 := pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 7) 3)
    let t3 := pick4 s0 s1 s2 s3 (Nat.land (Nat.shiftRight code 9) 3)
    let nb (rr : Nat) : Nat :=
      Nat.add (Nat.land (Nat.shiftRight rr t0) 1)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t1) 1) 1)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t2) 1) 2)
                 (Nat.shiftLeft (Nat.land (Nat.shiftRight rr t3) 1) 3)))
    let n0 := nb rr0; let n1 := nb rr1; let n2 := nb rr2; let n3 := nb rr3
    let fL (att : Nat) : Nat := Nat.land (Nat.shiftRight lut42P (Nat.mul att 9)) 511
    let a01 := fL (Nat.add n0 (Nat.add (Nat.shiftLeft n1 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r1) 1) 8)))
    let a23 := fL (Nat.add n2 (Nat.add (Nat.shiftLeft n3 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr2 r3) 1) 8)))
    let a02 := fL (Nat.add n0 (Nat.add (Nat.shiftLeft n2 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r2) 1) 8)))
    let a13 := fL (Nat.add n1 (Nat.add (Nat.shiftLeft n3 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r3) 1) 8)))
    let a03 := fL (Nat.add n0 (Nat.add (Nat.shiftLeft n3 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r3) 1) 8)))
    let a12 := fL (Nat.add n1 (Nat.add (Nat.shiftLeft n2 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r2) 1) 8)))
    let c (i j : Nat) : Nat := Nat.land (Nat.shiftRight (q4SymRow τ i) (Nat.mul j 72)) MASK72
    (Nat.add (c a01 a23) (Nat.add (c a02 a13) (c a03 a12)), 1)
  else (0, 0)

def t04LoopP (lut4P t4CanonP lut42P : Nat) (q0Row : Nat → Nat) (q4SymRow : Nat → Nat → Nat)
    (adj acc0 acc4 cnt4 : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat × Nat × Nat
  | [] => (acc0, acc4, cnt4)
  | (s0, s1, s2, s3, r0, r1, r2, r3) :: rest =>
    let rs0 := Nat.shiftRight adj (Nat.mul s0 8)
    let rs1 := Nat.shiftRight adj (Nat.mul s1 8)
    let rs2 := Nat.shiftRight adj (Nat.mul s2 8)
    let rs3 := Nat.shiftRight adj (Nat.mul s3 8)
    let rr0 := Nat.shiftRight adj (Nat.mul r0 8)
    let rr1 := Nat.shiftRight adj (Nat.mul r1 8)
    let rr2 := Nat.shiftRight adj (Nat.mul r2 8)
    let rr3 := Nat.shiftRight adj (Nat.mul r3 8)
    let mS := Nat.add (Nat.land (Nat.shiftRight rs0 s1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s2) 1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s2) 1) 2)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs0 s3) 1) 3)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rs1 s3) 1) 4)
               (Nat.shiftLeft (Nat.land (Nat.shiftRight rs2 s3) 1) 5)))))
    let mR := Nat.add (Nat.land (Nat.shiftRight rr0 r1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r2) 1) 1)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r2) 1) 2)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr0 r3) 1) 3)
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rr1 r3) 1) 4)
               (Nat.shiftLeft (Nat.land (Nat.shiftRight rr2 r3) 1) 5)))))
    let i0 := Nat.land (Nat.shiftRight lut4P (Nat.mul mS 4)) 15
    let j0 := Nat.land (Nat.shiftRight lut4P (Nat.mul mR 4)) 15
    let c0 := Nat.land (Nat.shiftRight (q0Row i0) (Nat.mul j0 64)) MASK64
    let p1 := evalT4OneP t4CanonP lut42P q4SymRow s0 s1 s2 s3 mS r1 r2 r3 rr0 rr1 rr2 rr3
    let p2 := evalT4OneP t4CanonP lut42P q4SymRow r0 r1 r2 r3 mR s1 s2 s3 rs0 rs1 rs2 rs3
    t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adj
      (Nat.add acc0 c0) (Nat.add acc4 (Nat.add p1.1 p2.1)) (Nat.add cnt4 (Nat.add p1.2 p2.2)) rest

def t2LoopP (lut23P : Nat) (q2SymRow : Nat → Nat)
    (adj accSum accCnt : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat × Nat
  | [] => (accSum, accCnt)
  | (u, v, r0, r1, r2, r3, r4, r5) :: rest =>
    let ru := Nat.shiftRight adj (Nat.mul u 8)
    match Nat.land (Nat.shiftRight ru v) 1 with
    | 1 => t2LoopP lut23P q2SymRow adj accSum accCnt rest
    | _ =>
      let rv := Nat.shiftRight adj (Nat.mul v 8)
      let nb (r : Nat) : Nat := Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ru r) 1) 1) (Nat.shiftLeft (Nat.land (Nat.shiftRight rv r) 1) 2)
      let n0 := nb r0; let n1 := nb r1; let n2 := nb r2
      let n3 := nb r3; let n4 := nb r4; let n5 := nb r5
      let rr0 := Nat.shiftRight adj (Nat.mul r0 8); let rr1 := Nat.shiftRight adj (Nat.mul r1 8)
      let rr2 := Nat.shiftRight adj (Nat.mul r2 8); let rr3 := Nat.shiftRight adj (Nat.mul r3 8); let rr4 := Nat.shiftRight adj (Nat.mul r4 8)
      let e01 := Nat.land (Nat.shiftRight rr0 r1) 1; let e02 := Nat.land (Nat.shiftRight rr0 r2) 1; let e03 := Nat.land (Nat.shiftRight rr0 r3) 1
      let e04 := Nat.land (Nat.shiftRight rr0 r4) 1; let e05 := Nat.land (Nat.shiftRight rr0 r5) 1; let e12 := Nat.land (Nat.shiftRight rr1 r2) 1
      let e13 := Nat.land (Nat.shiftRight rr1 r3) 1; let e14 := Nat.land (Nat.shiftRight rr1 r4) 1; let e15 := Nat.land (Nat.shiftRight rr1 r5) 1
      let e23 := Nat.land (Nat.shiftRight rr2 r3) 1; let e24 := Nat.land (Nat.shiftRight rr2 r4) 1; let e25 := Nat.land (Nat.shiftRight rr2 r5) 1
      let e34 := Nat.land (Nat.shiftRight rr3 r4) 1; let e35 := Nat.land (Nat.shiftRight rr3 r5) 1; let e45 := Nat.land (Nat.shiftRight rr4 r5) 1
      let mk3 (na nb_ nc eab eac ebc : Nat) : Nat :=
        Nat.land (Nat.shiftRight lut23P (Nat.mul (Nat.add na (Nat.add (Nat.shiftLeft nb_ 2) (Nat.add (Nat.shiftLeft (Nat.add eab nc) 5) (Nat.add (Nat.shiftLeft eac 8) (Nat.shiftLeft ebc 9))))) 7)) 127
      let c (i j : Nat) : Nat := Nat.land (Nat.shiftRight (q2SymRow i) (Nat.mul j 72)) MASK72
      let s10 :=
        Nat.add (c (mk3 n0 n1 n2 e01 e02 e12) (mk3 n3 n4 n5 e34 e35 e45))
        (Nat.add (c (mk3 n0 n1 n3 e01 e03 e13) (mk3 n2 n4 n5 e24 e25 e45))
        (Nat.add (c (mk3 n0 n1 n4 e01 e04 e14) (mk3 n2 n3 n5 e23 e25 e35))
        (Nat.add (c (mk3 n0 n1 n5 e01 e05 e15) (mk3 n2 n3 n4 e23 e24 e34))
        (Nat.add (c (mk3 n0 n2 n3 e02 e03 e23) (mk3 n1 n4 n5 e14 e15 e45))
        (Nat.add (c (mk3 n0 n2 n4 e02 e04 e24) (mk3 n1 n3 n5 e13 e15 e35))
        (Nat.add (c (mk3 n0 n2 n5 e02 e05 e25) (mk3 n1 n3 n4 e13 e14 e34))
        (Nat.add (c (mk3 n0 n3 n4 e03 e04 e34) (mk3 n1 n2 n5 e12 e15 e25))
        (Nat.add (c (mk3 n0 n3 n5 e03 e05 e35) (mk3 n1 n2 n4 e12 e14 e24))
                 (c (mk3 n0 n4 n5 e04 e05 e45) (mk3 n1 n2 n3 e12 e13 e23))))))))))
      t2LoopP lut23P q2SymRow adj (Nat.add accSum s10) (Nat.add accCnt 1) rest

def t6LoopP (nAct nRoot6 perm6P rootMask6P : Nat) (q6SymRow : Nat → Nat → Nat)
    (adj accSum accCnt : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → List Nat → Option (Nat × Nat)
  | [], [] => some (accSum, accCnt)
  | (u, v, s0, s1, s2, s3, s4, s5) :: rest, w :: ws =>
    let τ := Nat.div w 720
    let pidx := Nat.mod w 720
    if Nat.blt τ nRoot6 then
      let pc := Nat.land (Nat.shiftRight perm6P (Nat.mul pidx 18)) 262143
      let a0 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land pc 7)
      let a1 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight pc 3) 7)
      let a2 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight pc 6) 7)
      let a3 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight pc 9) 7)
      let a4 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight pc 12) 7)
      let a5 := pick6 s0 s1 s2 s3 s4 s5 (Nat.land (Nat.shiftRight pc 15) 7)
      let ra0 := Nat.shiftRight adj (Nat.mul a0 8); let ra1 := Nat.shiftRight adj (Nat.mul a1 8)
      let ra2 := Nat.shiftRight adj (Nat.mul a2 8); let ra3 := Nat.shiftRight adj (Nat.mul a3 8); let ra4 := Nat.shiftRight adj (Nat.mul a4 8)
      let m6 :=
        Nat.add (Nat.land (Nat.shiftRight ra0 a1) 1)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a2) 1) 1)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a2) 1) 2)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a3) 1) 3)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a3) 1) 4)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a3) 1) 5)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a4) 1) 6)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a4) 1) 7)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a4) 1) 8)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra3 a4) 1) 9)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra0 a5) 1) 10)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra1 a5) 1) 11)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra2 a5) 1) 12)
        (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ra3 a5) 1) 13)
                 (Nat.shiftLeft (Nat.land (Nat.shiftRight ra4 a5) 1) 14))))))))))))))
      if Nat.beq m6 (Nat.land (Nat.shiftRight rootMask6P (Nat.mul τ 15)) 32767) then
        if Nat.blt τ nAct then
          let ru := Nat.shiftRight adj (Nat.mul u 8)
          let rv := Nat.shiftRight adj (Nat.mul v 8)
          let nu := Nat.add (Nat.land (Nat.shiftRight ru a0) 1)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ru a1) 1) 1)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ru a2) 1) 2)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ru a3) 1) 3)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight ru a4) 1) 4)
                     (Nat.shiftLeft (Nat.land (Nat.shiftRight ru a5) 1) 5)))))
          let nv := Nat.add (Nat.land (Nat.shiftRight rv a0) 1)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rv a1) 1) 1)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rv a2) 1) 2)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rv a3) 1) 3)
            (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight rv a4) 1) 4)
                     (Nat.shiftLeft (Nat.land (Nat.shiftRight rv a5) 1) 5)))))
          let c := Nat.land (Nat.shiftRight (q6SymRow τ nu) (Nat.mul nv 80)) MASK80
          t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow adj (Nat.add accSum c) (Nat.add accCnt 1) rest ws
        else
          t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow adj accSum accCnt rest ws
      else none
    else none
  | _, _ => none

def checkOneGraphFused (QShift QShiftS QShift6 nAct nRoot6 target scale : Nat)
    (lut4P t4CanonP lut23P lut42P perm6P rootMask6P : Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4h t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (k5ms : List Nat) (g : Nat) (witsG witsC : List Nat) : Bool :=
  let adjG := packAdj64 g
  let adjC := Nat.xor adjG COMP_ADJ64
  match t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow adjG 0 0 t26f witsG,
        t6LoopP nAct nRoot6 perm6P rootMask6P q6SymRow adjC 0 0 t26f witsC with
  | some p6G, some p6C =>
    let p04G := t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adjG 0 0 0 t4h
    let p04C := t04LoopP lut4P t4CanonP lut42P q0Row q4SymRow adjC 0 0 0 t4h
    let p2G := t2LoopP lut23P q2SymRow adjG 0 0 t26f
    let p2C := t2LoopP lut23P q2SymRow adjC 0 0 t26f
    let posSum : Nat :=
      Nat.add target
      (Nat.add (Nat.mul 1152 (Nat.add p04G.1 p04C.1))
      (Nat.add (Nat.mul 72 (Nat.add p2G.1 p2C.1))
      (Nat.add (Nat.mul 8 (Nat.add p04G.2.1 p04C.2.1))
               (Nat.mul 2 (Nat.add p6G.1 p6C.1)))))
    let negShift : Nat :=
      Nat.add (Nat.mul 80640 QShift)
      (Nat.add (Nat.mul (Nat.add (Nat.mul 720 (Nat.add p2G.2 p2C.2)) (Nat.mul 24 (Nat.add p04G.2.2 p04C.2.2))) QShiftS)
               (Nat.mul (Nat.mul 2 (Nat.add p6G.2 p6C.2)) QShift6))
    Nat.ble posSum (Nat.add negShift (Nat.mul scale (k5LoopP g 0 k5ms)))
  | _, _ => false

def checkGraphShardFused (QShift QShiftS QShift6 nAct nRoot6 target scale : Nat)
    (lut4P t4CanonP lut23P lut42P perm6P rootMask6P : Nat)
    (q0Row q2SymRow : Nat → Nat) (q4SymRow q6SymRow : Nat → Nat → Nat)
    (t4h t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (k5ms : List Nat) : List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (g, wg, wc) :: rest =>
    if checkOneGraphFused QShift QShiftS QShift6 nAct nRoot6 target scale
         lut4P t4CanonP lut23P lut42P perm6P rootMask6P q0Row q2SymRow q4SymRow q6SymRow t4h t26f k5ms g wg wc then
      checkGraphShardFused QShift QShiftS QShift6 nAct nRoot6 target scale
        lut4P t4CanonP lut23P lut42P perm6P rootMask6P q0Row q2SymRow q4SymRow q6SymRow t4h t26f k5ms rest
    else false

def t4HalfExpand (t4h : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : List (List Nat × List Nat) :=
  t4h.flatMap fun (s0, s1, s2, s3, r0, r1, r2, r3) =>
    [([s0, s1, s2, s3], [r0, r1, r2, r3]), ([r0, r1, r2, r3], [s0, s1, s2, s3])]

def t26FlatToList (t26f : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : List (Nat × Nat × List Nat) :=
  t26f.map fun (u, v, s0, s1, s2, s3, s4, s5) => (u, v, [s0, s1, s2, s3, s4, s5])

def tuple8Valid (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let xs := [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2]
  xs.all (· < 8) && decide xs.Nodup

def k5MaskOfTuple (t : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (a, b, c, d, e) := t
  (1 <<< edgeBit a b) + (1 <<< edgeBit a c) + (1 <<< edgeBit a d) + (1 <<< edgeBit a e) +
  (1 <<< edgeBit b c) + (1 <<< edgeBit b d) + (1 <<< edgeBit b e) +
  (1 <<< edgeBit c d) + (1 <<< edgeBit c e) + (1 <<< edgeBit d e)

private theorem land_shiftRight_one (x k : Nat) :
    Nat.land (Nat.shiftRight x k) 1 = if Nat.testBit x k then 1 else 0 := by
  change (x >>> k) &&& 1 = if Nat.testBit x k then 1 else 0
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (x / 2 ^ k) % 2 = 1
  · simp [h]
  · have h0 : (x / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

private theorem testBit_shiftRight_nat (x a b : Nat) :
    Nat.testBit (Nat.shiftRight x a) b = Nat.testBit x (a + b) := by
  change Nat.testBit (x >>> a) b = Nat.testBit x (a + b)
  rw [Nat.testBit_shiftRight]

private def pick8 (r0 r1 r2 r3 r4 r5 r6 r7 u : Nat) : Nat :=
  match u with
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
  | 4 => r4 | 5 => r5 | 6 => r6 | _ => r7

private theorem testBit_byte (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2)
    (h4 : b4 < 2) (h5 : b5 < 2) (h6 : b6 < 2) (h7 : b7 < 2)
    (v : Nat) (hv : v < 8) :
    Nat.testBit (b0 + (2 * b1 + (4 * b2 + (8 * b3 + (16 * b4 + (32 * b5 + (64 * b6 + 128 * b7))))))) v =
      (pick8 b0 b1 b2 b3 b4 b5 b6 b7 v == 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdec : ∀ x : Nat, decide (x = 1) = (x == 1) := by
    intro x; cases x with | zero => rfl | succ n => cases n <;> rfl
  rw [hdec]
  congr 1
  match v with
  | 0 => change _ / 1 % 2 = b0; omega
  | 1 => change _ / 2 % 2 = b1; omega
  | 2 => change _ / 4 % 2 = b2; omega
  | 3 => change _ / 8 % 2 = b3; omega
  | 4 => change _ / 16 % 2 = b4; omega
  | 5 => change _ / 32 % 2 = b5; omega
  | 6 => change _ / 64 % 2 = b6; omega
  | 7 => change _ / 128 % 2 = b7; omega
  | _ + 8 => omega

private theorem testBit_pack8 (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (h0 : r0 < 256) (h1 : r1 < 256) (h2 : r2 < 256) (h3 : r3 < 256)
    (h4 : r4 < 256) (h5 : r5 < 256) (h6 : r6 < 256) (_h7 : r7 < 256)
    (u v : Nat) (hu : u < 8) (hv : v < 8) :
    Nat.testBit (Nat.add r0 (Nat.add (Nat.shiftLeft r1 8) (Nat.add (Nat.shiftLeft r2 16)
      (Nat.add (Nat.shiftLeft r3 24) (Nat.add (Nat.shiftLeft r4 32) (Nat.add (Nat.shiftLeft r5 40)
      (Nat.add (Nat.shiftLeft r6 48) (Nat.shiftLeft r7 56)))))))) (u * 8 + v) =
    Nat.testBit (pick8 r0 r1 r2 r3 r4 r5 r6 r7 u) v := by
  have hsh : ∀ a b k, a < 2 ^ k → (∀ i, i < k → Nat.testBit (a + (b <<< k)) i = Nat.testBit a i) ∧
      (∀ i, Nat.testBit (a + (b <<< k)) (k + i) = Nat.testBit b i) := by
    intro a b k ha
    exact ⟨fun i hi => testBit_add_shiftLeft_low ha hi, fun i => testBit_add_shiftLeft_high ha⟩
  have hrew : Nat.add r0 (Nat.add (Nat.shiftLeft r1 8) (Nat.add (Nat.shiftLeft r2 16)
      (Nat.add (Nat.shiftLeft r3 24) (Nat.add (Nat.shiftLeft r4 32) (Nat.add (Nat.shiftLeft r5 40)
      (Nat.add (Nat.shiftLeft r6 48) (Nat.shiftLeft r7 56))))))) =
      r0 + ((r1 + ((r2 + ((r3 + ((r4 + ((r5 + ((r6 + (r7 <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8) := by
    have e7 : Nat.add (Nat.shiftLeft r6 48) (Nat.shiftLeft r7 56) =
        Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 48 := by
      change (r6 <<< 48) + (r7 <<< (8 + 48)) = (r6 + (r7 <<< 8)) <<< 48
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    have e6 : Nat.add (Nat.shiftLeft r5 40) (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 48) =
        Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 40 := by
      change (r5 <<< 40) + (_ <<< (8 + 40)) = (r5 + (_ <<< 8)) <<< 40
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    have e5 : Nat.add (Nat.shiftLeft r4 32) (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 40) =
        Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 32 := by
      change (r4 <<< 32) + (_ <<< (8 + 32)) = (r4 + (_ <<< 8)) <<< 32
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    have e4 : Nat.add (Nat.shiftLeft r3 24) (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 32) =
        Nat.shiftLeft (Nat.add r3 (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 8)) 24 := by
      change (r3 <<< 24) + (_ <<< (8 + 24)) = (r3 + (_ <<< 8)) <<< 24
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    have e3 : Nat.add (Nat.shiftLeft r2 16) (Nat.shiftLeft (Nat.add r3 (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 8)) 24) =
        Nat.shiftLeft (Nat.add r2 (Nat.shiftLeft (Nat.add r3 (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 8)) 8)) 16 := by
      change (r2 <<< 16) + (_ <<< (8 + 16)) = (r2 + (_ <<< 8)) <<< 16
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    have e2 : Nat.add (Nat.shiftLeft r1 8) (Nat.shiftLeft (Nat.add r2 (Nat.shiftLeft (Nat.add r3 (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 8)) 8)) 16) =
        Nat.shiftLeft (Nat.add r1 (Nat.shiftLeft (Nat.add r2 (Nat.shiftLeft (Nat.add r3 (Nat.shiftLeft (Nat.add r4 (Nat.shiftLeft (Nat.add r5 (Nat.shiftLeft (Nat.add r6 (Nat.shiftLeft r7 8)) 8)) 8)) 8)) 8)) 8)) 8 := by
      change (r1 <<< 8) + (_ <<< (8 + 8)) = (r1 + (_ <<< 8)) <<< 8
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    rw [e7, e6, e5, e4, e3, e2]
    rfl
  rw [hrew]
  match u, hu with
  | 0, _ =>
    have hidx : 0 * 8 + v = v := by omega
    rw [hidx]; exact (hsh r0 _ 8 h0).1 v hv
  | 1, _ =>
    have hidx : 1 * 8 + v = 8 + v := by omega
    rw [hidx, (hsh r0 _ 8 h0).2 v]; exact (hsh r1 _ 8 h1).1 v hv
  | 2, _ =>
    have hidx : 2 * 8 + v = 8 + (8 + v) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2]; exact (hsh r2 _ 8 h2).1 v hv
  | 3, _ =>
    have hidx : 3 * 8 + v = 8 + (8 + (8 + v)) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2, (hsh r2 _ 8 h2).2]; exact (hsh r3 _ 8 h3).1 v hv
  | 4, _ =>
    have hidx : 4 * 8 + v = 8 + (8 + (8 + (8 + v))) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2, (hsh r2 _ 8 h2).2, (hsh r3 _ 8 h3).2]; exact (hsh r4 _ 8 h4).1 v hv
  | 5, _ =>
    have hidx : 5 * 8 + v = 8 + (8 + (8 + (8 + (8 + v)))) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2, (hsh r2 _ 8 h2).2, (hsh r3 _ 8 h3).2, (hsh r4 _ 8 h4).2]; exact (hsh r5 _ 8 h5).1 v hv
  | 6, _ =>
    have hidx : 6 * 8 + v = 8 + (8 + (8 + (8 + (8 + (8 + v))))) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2, (hsh r2 _ 8 h2).2, (hsh r3 _ 8 h3).2, (hsh r4 _ 8 h4).2, (hsh r5 _ 8 h5).2]; exact (hsh r6 _ 8 h6).1 v hv
  | 7, _ =>
    have hidx : 7 * 8 + v = 8 + (8 + (8 + (8 + (8 + (8 + (8 + v)))))) := by omega
    rw [hidx, (hsh r0 _ 8 h0).2, (hsh r1 _ 8 h1).2, (hsh r2 _ 8 h2).2, (hsh r3 _ 8 h3).2, (hsh r4 _ 8 h4).2, (hsh r5 _ 8 h5).2, (hsh r6 _ 8 h6).2]
    rfl
  | _ + 8, hu => omega

theorem packAdj64_bit (g u v : Nat) (hu : u < 8) (hv : v < 8) (huv : u ≠ v) :
    Nat.land (Nat.shiftRight (Nat.shiftRight (packAdj64 g) (Nat.mul u 8)) v) 1 =
      if hasEdge g u v then 1 else 0 := by
  rw [land_shiftRight_one, testBit_shiftRight_nat]
  suffices h : Nat.testBit (packAdj64 g) (Nat.mul u 8 + v) = hasEdge g u v by
    rw [h]
  have hbit : ∀ k, Nat.land (Nat.shiftRight g k) 1 < 2 := by
    intro k; rw [land_shiftRight_one]; split <;> omega
  have hbit0 : Nat.land g 1 < 2 := by
    have := hbit 0; simpa using this
  have h1eq : ∀ k, (Nat.land (Nat.shiftRight g k) 1 == 1) = Nat.testBit g k := by
    intro k; rw [land_shiftRight_one]; cases Nat.testBit g k <;> rfl
  have h0eq : (Nat.land g 1 == 1) = Nat.testBit g 0 := by
    have := h1eq 0; simpa using this
  unfold packAdj64
  dsimp only
  have hmul : Nat.mul u 8 = u * 8 := rfl
  rw [hmul]
  have hadd : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  have hml : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
  rw [testBit_pack8 _ _ _ _ _ _ _ _
    (by simp only [hadd, hml]; have := hbit0; have := hbit 1; have := hbit 3; have := hbit 6; have := hbit 10; have := hbit 15; have := hbit 21; omega)
    (by simp only [hadd, hml]; have := hbit0; have := hbit 2; have := hbit 4; have := hbit 7; have := hbit 11; have := hbit 16; have := hbit 22; omega)
    (by simp only [hadd, hml]; have := hbit 1; have := hbit 2; have := hbit 5; have := hbit 8; have := hbit 12; have := hbit 17; have := hbit 23; omega)
    (by simp only [hadd, hml]; have := hbit 3; have := hbit 4; have := hbit 5; have := hbit 9; have := hbit 13; have := hbit 18; have := hbit 24; omega)
    (by simp only [hadd, hml]; have := hbit 6; have := hbit 7; have := hbit 8; have := hbit 9; have := hbit 14; have := hbit 19; have := hbit 25; omega)
    (by simp only [hadd, hml]; have := hbit 10; have := hbit 11; have := hbit 12; have := hbit 13; have := hbit 14; have := hbit 20; have := hbit 26; omega)
    (by simp only [hadd, hml]; have := hbit 15; have := hbit 16; have := hbit 17; have := hbit 18; have := hbit 19; have := hbit 20; have := hbit 27; omega)
    (by simp only [hadd, hml]; have := hbit 21; have := hbit 22; have := hbit 23; have := hbit 24; have := hbit 25; have := hbit 26; have := hbit 27; omega)
    u v hu hv]
  match u, hu with
  | 0, _ =>
    simp only [pick8]
    have h0' : Nat.add (Nat.mul 2 (Nat.land g 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 1) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 3) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 6) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 10) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 15) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 21) 1))))))) =
      0 + (2 * (Nat.land g 1) + (4 * (Nat.land (Nat.shiftRight g 1) 1) + (8 * (Nat.land (Nat.shiftRight g 3) 1) + (16 * (Nat.land (Nat.shiftRight g 6) 1) + (32 * (Nat.land (Nat.shiftRight g 10) 1) + (64 * (Nat.land (Nat.shiftRight g 15) 1) + 128 * (Nat.land (Nat.shiftRight g 21) 1))))))) := by simp only [hadd, hml]; omega
    rw [h0', testBit_byte 0 _ _ _ _ _ _ _ (by omega) hbit0 (hbit 1) (hbit 3) (hbit 6) (hbit 10) (hbit 15) (hbit 21) v hv]
    match v, hv, huv with
    | 0, _, h => exact absurd rfl h
    | 1, _, _ => exact h0eq
    | 2, _, _ => exact h1eq 1
    | 3, _, _ => exact h1eq 3
    | 4, _, _ => exact h1eq 6
    | 5, _, _ => exact h1eq 10
    | 6, _, _ => exact h1eq 15
    | 7, _, _ => exact h1eq 21
    | _ + 8, hv, _ => omega
  | 1, _ =>
    simp only [pick8]
    have h1' : Nat.add (Nat.land g 1) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 2) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 4) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 7) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 11) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 16) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 22) 1))))))) =
      (Nat.land g 1) + (2 * 0 + (4 * (Nat.land (Nat.shiftRight g 2) 1) + (8 * (Nat.land (Nat.shiftRight g 4) 1) + (16 * (Nat.land (Nat.shiftRight g 7) 1) + (32 * (Nat.land (Nat.shiftRight g 11) 1) + (64 * (Nat.land (Nat.shiftRight g 16) 1) + 128 * (Nat.land (Nat.shiftRight g 22) 1))))))) := by simp only [hadd, hml]; omega
    rw [h1', testBit_byte _ 0 _ _ _ _ _ _ hbit0 (by omega) (hbit 2) (hbit 4) (hbit 7) (hbit 11) (hbit 16) (hbit 22) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h0eq
    | 1, _, h => exact absurd rfl h
    | 2, _, _ => exact h1eq 2
    | 3, _, _ => exact h1eq 4
    | 4, _, _ => exact h1eq 7
    | 5, _, _ => exact h1eq 11
    | 6, _, _ => exact h1eq 16
    | 7, _, _ => exact h1eq 22
    | _ + 8, hv, _ => omega
  | 2, _ =>
    simp only [pick8]
    have h2' : Nat.add (Nat.land (Nat.shiftRight g 1) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 2) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 5) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 8) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 12) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 17) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 23) 1))))))) =
      (Nat.land (Nat.shiftRight g 1) 1) + (2 * (Nat.land (Nat.shiftRight g 2) 1) + (4 * 0 + (8 * (Nat.land (Nat.shiftRight g 5) 1) + (16 * (Nat.land (Nat.shiftRight g 8) 1) + (32 * (Nat.land (Nat.shiftRight g 12) 1) + (64 * (Nat.land (Nat.shiftRight g 17) 1) + 128 * (Nat.land (Nat.shiftRight g 23) 1))))))) := by simp only [hadd, hml]; omega
    rw [h2', testBit_byte _ _ 0 _ _ _ _ _ (hbit 1) (hbit 2) (by omega) (hbit 5) (hbit 8) (hbit 12) (hbit 17) (hbit 23) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 1
    | 1, _, _ => exact h1eq 2
    | 2, _, h => exact absurd rfl h
    | 3, _, _ => exact h1eq 5
    | 4, _, _ => exact h1eq 8
    | 5, _, _ => exact h1eq 12
    | 6, _, _ => exact h1eq 17
    | 7, _, _ => exact h1eq 23
    | _ + 8, hv, _ => omega
  | 3, _ =>
    simp only [pick8]
    have h3' : Nat.add (Nat.land (Nat.shiftRight g 3) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 4) 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 5) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 9) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 13) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 18) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 24) 1))))))) =
      (Nat.land (Nat.shiftRight g 3) 1) + (2 * (Nat.land (Nat.shiftRight g 4) 1) + (4 * (Nat.land (Nat.shiftRight g 5) 1) + (8 * 0 + (16 * (Nat.land (Nat.shiftRight g 9) 1) + (32 * (Nat.land (Nat.shiftRight g 13) 1) + (64 * (Nat.land (Nat.shiftRight g 18) 1) + 128 * (Nat.land (Nat.shiftRight g 24) 1))))))) := by simp only [hadd, hml]; omega
    rw [h3', testBit_byte _ _ _ 0 _ _ _ _ (hbit 3) (hbit 4) (hbit 5) (by omega) (hbit 9) (hbit 13) (hbit 18) (hbit 24) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 3
    | 1, _, _ => exact h1eq 4
    | 2, _, _ => exact h1eq 5
    | 3, _, h => exact absurd rfl h
    | 4, _, _ => exact h1eq 9
    | 5, _, _ => exact h1eq 13
    | 6, _, _ => exact h1eq 18
    | 7, _, _ => exact h1eq 24
    | _ + 8, hv, _ => omega
  | 4, _ =>
    simp only [pick8]
    have h4' : Nat.add (Nat.land (Nat.shiftRight g 6) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 7) 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 8) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 9) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 14) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 19) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 25) 1))))))) =
      (Nat.land (Nat.shiftRight g 6) 1) + (2 * (Nat.land (Nat.shiftRight g 7) 1) + (4 * (Nat.land (Nat.shiftRight g 8) 1) + (8 * (Nat.land (Nat.shiftRight g 9) 1) + (16 * 0 + (32 * (Nat.land (Nat.shiftRight g 14) 1) + (64 * (Nat.land (Nat.shiftRight g 19) 1) + 128 * (Nat.land (Nat.shiftRight g 25) 1))))))) := by simp only [hadd, hml]; omega
    rw [h4', testBit_byte _ _ _ _ 0 _ _ _ (hbit 6) (hbit 7) (hbit 8) (hbit 9) (by omega) (hbit 14) (hbit 19) (hbit 25) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 6
    | 1, _, _ => exact h1eq 7
    | 2, _, _ => exact h1eq 8
    | 3, _, _ => exact h1eq 9
    | 4, _, h => exact absurd rfl h
    | 5, _, _ => exact h1eq 14
    | 6, _, _ => exact h1eq 19
    | 7, _, _ => exact h1eq 25
    | _ + 8, hv, _ => omega
  | 5, _ =>
    simp only [pick8]
    have h5' : Nat.add (Nat.land (Nat.shiftRight g 10) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 11) 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 12) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 13) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 14) 1)) (Nat.add (Nat.mul 64 (Nat.land (Nat.shiftRight g 20) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 26) 1))))))) =
      (Nat.land (Nat.shiftRight g 10) 1) + (2 * (Nat.land (Nat.shiftRight g 11) 1) + (4 * (Nat.land (Nat.shiftRight g 12) 1) + (8 * (Nat.land (Nat.shiftRight g 13) 1) + (16 * (Nat.land (Nat.shiftRight g 14) 1) + (32 * 0 + (64 * (Nat.land (Nat.shiftRight g 20) 1) + 128 * (Nat.land (Nat.shiftRight g 26) 1))))))) := by simp only [hadd, hml]; omega
    rw [h5', testBit_byte _ _ _ _ _ 0 _ _ (hbit 10) (hbit 11) (hbit 12) (hbit 13) (hbit 14) (by omega) (hbit 20) (hbit 26) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 10
    | 1, _, _ => exact h1eq 11
    | 2, _, _ => exact h1eq 12
    | 3, _, _ => exact h1eq 13
    | 4, _, _ => exact h1eq 14
    | 5, _, h => exact absurd rfl h
    | 6, _, _ => exact h1eq 20
    | 7, _, _ => exact h1eq 26
    | _ + 8, hv, _ => omega
  | 6, _ =>
    simp only [pick8]
    have h6' : Nat.add (Nat.land (Nat.shiftRight g 15) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 16) 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 17) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 18) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 19) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 20) 1)) (Nat.mul 128 (Nat.land (Nat.shiftRight g 27) 1))))))) =
      (Nat.land (Nat.shiftRight g 15) 1) + (2 * (Nat.land (Nat.shiftRight g 16) 1) + (4 * (Nat.land (Nat.shiftRight g 17) 1) + (8 * (Nat.land (Nat.shiftRight g 18) 1) + (16 * (Nat.land (Nat.shiftRight g 19) 1) + (32 * (Nat.land (Nat.shiftRight g 20) 1) + (64 * 0 + 128 * (Nat.land (Nat.shiftRight g 27) 1))))))) := by simp only [hadd, hml]; omega
    rw [h6', testBit_byte _ _ _ _ _ _ 0 _ (hbit 15) (hbit 16) (hbit 17) (hbit 18) (hbit 19) (hbit 20) (by omega) (hbit 27) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 15
    | 1, _, _ => exact h1eq 16
    | 2, _, _ => exact h1eq 17
    | 3, _, _ => exact h1eq 18
    | 4, _, _ => exact h1eq 19
    | 5, _, _ => exact h1eq 20
    | 6, _, h => exact absurd rfl h
    | 7, _, _ => exact h1eq 27
    | _ + 8, hv, _ => omega
  | 7, _ =>
    simp only [pick8]
    have h7' : Nat.add (Nat.land (Nat.shiftRight g 21) 1) (Nat.add (Nat.mul 2 (Nat.land (Nat.shiftRight g 22) 1)) (Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight g 23) 1)) (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight g 24) 1)) (Nat.add (Nat.mul 16 (Nat.land (Nat.shiftRight g 25) 1)) (Nat.add (Nat.mul 32 (Nat.land (Nat.shiftRight g 26) 1)) (Nat.mul 64 (Nat.land (Nat.shiftRight g 27) 1))))))) =
      (Nat.land (Nat.shiftRight g 21) 1) + (2 * (Nat.land (Nat.shiftRight g 22) 1) + (4 * (Nat.land (Nat.shiftRight g 23) 1) + (8 * (Nat.land (Nat.shiftRight g 24) 1) + (16 * (Nat.land (Nat.shiftRight g 25) 1) + (32 * (Nat.land (Nat.shiftRight g 26) 1) + (64 * (Nat.land (Nat.shiftRight g 27) 1) + 128 * 0)))))) := by simp only [hadd, hml]; omega
    rw [h7', testBit_byte _ _ _ _ _ _ _ 0 (hbit 21) (hbit 22) (hbit 23) (hbit 24) (hbit 25) (hbit 26) (hbit 27) (by omega) v hv]
    match v, hv, huv with
    | 0, _, _ => exact h1eq 21
    | 1, _, _ => exact h1eq 22
    | 2, _, _ => exact h1eq 23
    | 3, _, _ => exact h1eq 24
    | 4, _, _ => exact h1eq 25
    | 5, _, _ => exact h1eq 26
    | 6, _, _ => exact h1eq 27
    | 7, _, h => exact absurd rfl h
    | _ + 8, hv, _ => omega
  | _ + 8, hu => omega

private theorem comp_adj64_bit_chk :
    (List.range 8).all (fun u => (List.range 8).all (fun v =>
      if u == v then true else Nat.testBit COMP_ADJ64 (u * 8 + v))) = true := by
  decide +kernel

theorem packAdj64_comp_bit (g u v : Nat) (hu : u < 8) (hv : v < 8) (huv : u ≠ v) :
    Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.xor (packAdj64 g) COMP_ADJ64) (Nat.mul u 8)) v) 1 =
      if hasEdge (complement8 g) u v then 1 else 0 := by
  rw [land_shiftRight_one, testBit_shiftRight_nat, hasEdge_complement8 g hu hv huv]
  have h1 := packAdj64_bit g u v hu hv huv
  rw [land_shiftRight_one, testBit_shiftRight_nat] at h1
  have htb : Nat.testBit (packAdj64 g) (u * 8 + v) = hasEdge g u v := by
    cases h : Nat.testBit (packAdj64 g) (u * 8 + v) <;> cases h2 : hasEdge g u v <;> simp_all
  have hcomp : Nat.testBit COMP_ADJ64 (u * 8 + v) = true := by
    have ha := List.all_eq_true.mp (List.all_eq_true.mp comp_adj64_bit_chk u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
    have hne : (u == v) = false := beq_false_of_ne huv
    rw [hne] at ha; exact ha
  have hmul : Nat.mul u 8 = u * 8 := rfl
  rw [hmul]
  change (if Nat.testBit (packAdj64 g ^^^ COMP_ADJ64) (u * 8 + v) then 1 else 0) = _
  rw [Nat.testBit_xor, htb, hcomp]
  cases hasEdge g u v <;> rfl

end C89bRamseyK5
