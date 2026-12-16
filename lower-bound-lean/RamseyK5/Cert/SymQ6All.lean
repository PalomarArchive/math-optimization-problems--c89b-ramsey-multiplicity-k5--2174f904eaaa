module

public import RamseyK5.Cert.SymQAll
public import RamseyK5.Cert.SymQ6_0
public import RamseyK5.Cert.SymQ6_1
public import RamseyK5.Cert.SymQ6_2
public import RamseyK5.Cert.SymQ6_3
public import RamseyK5.Cert.SymQ6_4
public import RamseyK5.Cert.SymQ6_5
public import RamseyK5.Cert.SymQ6_6
public import RamseyK5.Cert.SymQ6_7
public import RamseyK5.Cert.SymQ6_8
public import RamseyK5.Cert.SymQ6_9
public import RamseyK5.Cert.SymQ6_10
public import RamseyK5.Cert.SymQ6_11
public import RamseyK5.Cert.SymQ6_12
public import RamseyK5.Cert.SymQ6_13
public import RamseyK5.Cert.SymQ6_14
public import RamseyK5.Cert.SymQ6_15

@[expose] public section

namespace C89bRamseyK5.Cert

def QBITS_SYM6 : Nat := 80
def QSHIFT_SYM6 : Nat := 18889465931478580854784

def q6SymRowFn (τ i : Nat) : Nat :=
  if τ < 78 then (if τ < 39 then (if τ < 19 then (if τ < 9 then (if τ < 4 then (if τ < 2 then (if τ < 1 then q6Sym_0_qRow i else q6Sym_1_qRow i) else (if τ < 3 then q6Sym_2_qRow i else q6Sym_3_qRow i)) else (if τ < 6 then (if τ < 5 then q6Sym_4_qRow i else q6Sym_5_qRow i) else (if τ < 7 then q6Sym_6_qRow i else (if τ < 8 then q6Sym_7_qRow i else q6Sym_8_qRow i)))) else (if τ < 14 then (if τ < 11 then (if τ < 10 then q6Sym_9_qRow i else q6Sym_10_qRow i) else (if τ < 12 then q6Sym_11_qRow i else (if τ < 13 then q6Sym_12_qRow i else q6Sym_13_qRow i))) else (if τ < 16 then (if τ < 15 then q6Sym_14_qRow i else q6Sym_15_qRow i) else (if τ < 17 then q6Sym_16_qRow i else (if τ < 18 then q6Sym_17_qRow i else q6Sym_18_qRow i))))) else (if τ < 29 then (if τ < 24 then (if τ < 21 then (if τ < 20 then q6Sym_19_qRow i else q6Sym_20_qRow i) else (if τ < 22 then q6Sym_21_qRow i else (if τ < 23 then q6Sym_22_qRow i else q6Sym_23_qRow i))) else (if τ < 26 then (if τ < 25 then q6Sym_24_qRow i else q6Sym_25_qRow i) else (if τ < 27 then q6Sym_26_qRow i else (if τ < 28 then q6Sym_27_qRow i else q6Sym_28_qRow i)))) else (if τ < 34 then (if τ < 31 then (if τ < 30 then q6Sym_29_qRow i else q6Sym_30_qRow i) else (if τ < 32 then q6Sym_31_qRow i else (if τ < 33 then q6Sym_32_qRow i else q6Sym_33_qRow i))) else (if τ < 36 then (if τ < 35 then q6Sym_34_qRow i else q6Sym_35_qRow i) else (if τ < 37 then q6Sym_36_qRow i else (if τ < 38 then q6Sym_37_qRow i else q6Sym_38_qRow i)))))) else (if τ < 58 then (if τ < 48 then (if τ < 43 then (if τ < 41 then (if τ < 40 then q6Sym_39_qRow i else q6Sym_40_qRow i) else (if τ < 42 then q6Sym_41_qRow i else q6Sym_42_qRow i)) else (if τ < 45 then (if τ < 44 then q6Sym_43_qRow i else q6Sym_44_qRow i) else (if τ < 46 then q6Sym_45_qRow i else (if τ < 47 then q6Sym_46_qRow i else q6Sym_47_qRow i)))) else (if τ < 53 then (if τ < 50 then (if τ < 49 then q6Sym_48_qRow i else q6Sym_49_qRow i) else (if τ < 51 then q6Sym_50_qRow i else (if τ < 52 then q6Sym_51_qRow i else q6Sym_52_qRow i))) else (if τ < 55 then (if τ < 54 then q6Sym_53_qRow i else q6Sym_54_qRow i) else (if τ < 56 then q6Sym_55_qRow i else (if τ < 57 then q6Sym_56_qRow i else q6Sym_57_qRow i))))) else (if τ < 68 then (if τ < 63 then (if τ < 60 then (if τ < 59 then q6Sym_58_qRow i else q6Sym_59_qRow i) else (if τ < 61 then q6Sym_60_qRow i else (if τ < 62 then q6Sym_61_qRow i else q6Sym_62_qRow i))) else (if τ < 65 then (if τ < 64 then q6Sym_63_qRow i else q6Sym_64_qRow i) else (if τ < 66 then q6Sym_65_qRow i else (if τ < 67 then q6Sym_66_qRow i else q6Sym_67_qRow i)))) else (if τ < 73 then (if τ < 70 then (if τ < 69 then q6Sym_68_qRow i else q6Sym_69_qRow i) else (if τ < 71 then q6Sym_70_qRow i else (if τ < 72 then q6Sym_71_qRow i else q6Sym_72_qRow i))) else (if τ < 75 then (if τ < 74 then q6Sym_73_qRow i else q6Sym_74_qRow i) else (if τ < 76 then q6Sym_75_qRow i else (if τ < 77 then q6Sym_76_qRow i else q6Sym_77_qRow i))))))) else 0

theorem hq6_sym : ∀ τ, τ < 78 → ∀ i, i < 64 → ∀ j, j < 64 → fastRowCell QBITS QSHIFT (q6RowFn τ i) j = fastRowCell QBITS QSHIFT (q6RowFn τ j) i := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact hq6_0_sym
  | 1, _ => exact hq6_1_sym
  | 2, _ => exact hq6_2_sym
  | 3, _ => exact hq6_3_sym
  | 4, _ => exact hq6_4_sym
  | 5, _ => exact hq6_5_sym
  | 6, _ => exact hq6_6_sym
  | 7, _ => exact hq6_7_sym
  | 8, _ => exact hq6_8_sym
  | 9, _ => exact hq6_9_sym
  | 10, _ => exact hq6_10_sym
  | 11, _ => exact hq6_11_sym
  | 12, _ => exact hq6_12_sym
  | 13, _ => exact hq6_13_sym
  | 14, _ => exact hq6_14_sym
  | 15, _ => exact hq6_15_sym
  | 16, _ => exact hq6_16_sym
  | 17, _ => exact hq6_17_sym
  | 18, _ => exact hq6_18_sym
  | 19, _ => exact hq6_19_sym
  | 20, _ => exact hq6_20_sym
  | 21, _ => exact hq6_21_sym
  | 22, _ => exact hq6_22_sym
  | 23, _ => exact hq6_23_sym
  | 24, _ => exact hq6_24_sym
  | 25, _ => exact hq6_25_sym
  | 26, _ => exact hq6_26_sym
  | 27, _ => exact hq6_27_sym
  | 28, _ => exact hq6_28_sym
  | 29, _ => exact hq6_29_sym
  | 30, _ => exact hq6_30_sym
  | 31, _ => exact hq6_31_sym
  | 32, _ => exact hq6_32_sym
  | 33, _ => exact hq6_33_sym
  | 34, _ => exact hq6_34_sym
  | 35, _ => exact hq6_35_sym
  | 36, _ => exact hq6_36_sym
  | 37, _ => exact hq6_37_sym
  | 38, _ => exact hq6_38_sym
  | 39, _ => exact hq6_39_sym
  | 40, _ => exact hq6_40_sym
  | 41, _ => exact hq6_41_sym
  | 42, _ => exact hq6_42_sym
  | 43, _ => exact hq6_43_sym
  | 44, _ => exact hq6_44_sym
  | 45, _ => exact hq6_45_sym
  | 46, _ => exact hq6_46_sym
  | 47, _ => exact hq6_47_sym
  | 48, _ => exact hq6_48_sym
  | 49, _ => exact hq6_49_sym
  | 50, _ => exact hq6_50_sym
  | 51, _ => exact hq6_51_sym
  | 52, _ => exact hq6_52_sym
  | 53, _ => exact hq6_53_sym
  | 54, _ => exact hq6_54_sym
  | 55, _ => exact hq6_55_sym
  | 56, _ => exact hq6_56_sym
  | 57, _ => exact hq6_57_sym
  | 58, _ => exact hq6_58_sym
  | 59, _ => exact hq6_59_sym
  | 60, _ => exact hq6_60_sym
  | 61, _ => exact hq6_61_sym
  | 62, _ => exact hq6_62_sym
  | 63, _ => exact hq6_63_sym
  | 64, _ => exact hq6_64_sym
  | 65, _ => exact hq6_65_sym
  | 66, _ => exact hq6_66_sym
  | 67, _ => exact hq6_67_sym
  | 68, _ => exact hq6_68_sym
  | 69, _ => exact hq6_69_sym
  | 70, _ => exact hq6_70_sym
  | 71, _ => exact hq6_71_sym
  | 72, _ => exact hq6_72_sym
  | 73, _ => exact hq6_73_sym
  | 74, _ => exact hq6_74_sym
  | 75, _ => exact hq6_75_sym
  | 76, _ => exact hq6_76_sym
  | 77, _ => exact hq6_77_sym
  | _ + 78, hτ => omega

theorem hq6Sym_eq : ∀ τ, τ < 78 → ∀ i, i < 64 → ∀ j, j < 64 → fastRowCell QBITS_SYM6 QSHIFT_SYM6 (q6SymRowFn τ i) j = sumListInt (aut6Fn τ) (fun ρ => fastRowCell QBITS QSHIFT (q6RowFn τ (permNbhd6 ρ i)) (permNbhd6 ρ j)) := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact q6Sym_0_eq
  | 1, _ => exact q6Sym_1_eq
  | 2, _ => exact q6Sym_2_eq
  | 3, _ => exact q6Sym_3_eq
  | 4, _ => exact q6Sym_4_eq
  | 5, _ => exact q6Sym_5_eq
  | 6, _ => exact q6Sym_6_eq
  | 7, _ => exact q6Sym_7_eq
  | 8, _ => exact q6Sym_8_eq
  | 9, _ => exact q6Sym_9_eq
  | 10, _ => exact q6Sym_10_eq
  | 11, _ => exact q6Sym_11_eq
  | 12, _ => exact q6Sym_12_eq
  | 13, _ => exact q6Sym_13_eq
  | 14, _ => exact q6Sym_14_eq
  | 15, _ => exact q6Sym_15_eq
  | 16, _ => exact q6Sym_16_eq
  | 17, _ => exact q6Sym_17_eq
  | 18, _ => exact q6Sym_18_eq
  | 19, _ => exact q6Sym_19_eq
  | 20, _ => exact q6Sym_20_eq
  | 21, _ => exact q6Sym_21_eq
  | 22, _ => exact q6Sym_22_eq
  | 23, _ => exact q6Sym_23_eq
  | 24, _ => exact q6Sym_24_eq
  | 25, _ => exact q6Sym_25_eq
  | 26, _ => exact q6Sym_26_eq
  | 27, _ => exact q6Sym_27_eq
  | 28, _ => exact q6Sym_28_eq
  | 29, _ => exact q6Sym_29_eq
  | 30, _ => exact q6Sym_30_eq
  | 31, _ => exact q6Sym_31_eq
  | 32, _ => exact q6Sym_32_eq
  | 33, _ => exact q6Sym_33_eq
  | 34, _ => exact q6Sym_34_eq
  | 35, _ => exact q6Sym_35_eq
  | 36, _ => exact q6Sym_36_eq
  | 37, _ => exact q6Sym_37_eq
  | 38, _ => exact q6Sym_38_eq
  | 39, _ => exact q6Sym_39_eq
  | 40, _ => exact q6Sym_40_eq
  | 41, _ => exact q6Sym_41_eq
  | 42, _ => exact q6Sym_42_eq
  | 43, _ => exact q6Sym_43_eq
  | 44, _ => exact q6Sym_44_eq
  | 45, _ => exact q6Sym_45_eq
  | 46, _ => exact q6Sym_46_eq
  | 47, _ => exact q6Sym_47_eq
  | 48, _ => exact q6Sym_48_eq
  | 49, _ => exact q6Sym_49_eq
  | 50, _ => exact q6Sym_50_eq
  | 51, _ => exact q6Sym_51_eq
  | 52, _ => exact q6Sym_52_eq
  | 53, _ => exact q6Sym_53_eq
  | 54, _ => exact q6Sym_54_eq
  | 55, _ => exact q6Sym_55_eq
  | 56, _ => exact q6Sym_56_eq
  | 57, _ => exact q6Sym_57_eq
  | 58, _ => exact q6Sym_58_eq
  | 59, _ => exact q6Sym_59_eq
  | 60, _ => exact q6Sym_60_eq
  | 61, _ => exact q6Sym_61_eq
  | 62, _ => exact q6Sym_62_eq
  | 63, _ => exact q6Sym_63_eq
  | 64, _ => exact q6Sym_64_eq
  | 65, _ => exact q6Sym_65_eq
  | 66, _ => exact q6Sym_66_eq
  | 67, _ => exact q6Sym_67_eq
  | 68, _ => exact q6Sym_68_eq
  | 69, _ => exact q6Sym_69_eq
  | 70, _ => exact q6Sym_70_eq
  | 71, _ => exact q6Sym_71_eq
  | 72, _ => exact q6Sym_72_eq
  | 73, _ => exact q6Sym_73_eq
  | 74, _ => exact q6Sym_74_eq
  | 75, _ => exact q6Sym_75_eq
  | 76, _ => exact q6Sym_76_eq
  | 77, _ => exact q6Sym_77_eq
  | _ + 78, hτ => omega

theorem haut6_sub_act : ∀ τ, τ < 78 → ∀ ρ ∈ aut6Fn τ, ρ ∈ allPerms6 := fun τ hτ => haut6_sub_fn τ (by omega)

end C89bRamseyK5.Cert
end
