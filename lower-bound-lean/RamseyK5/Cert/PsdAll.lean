module

public import RamseyK5.Cert.Tables
public import RamseyK5.Cert.Aut6Disj0
public import RamseyK5.Cert.Aut6Disj1
public import RamseyK5.Cert.Aut6Disj2
public import RamseyK5.Cert.Aut6Disj3
public import RamseyK5.Cert.PsdT02
public import RamseyK5.Cert.PsdT4_0
public import RamseyK5.Cert.PsdT4_0_Chk
public import RamseyK5.Cert.PsdT4_1
public import RamseyK5.Cert.PsdT4_1_Chk
public import RamseyK5.Cert.PsdT4_2
public import RamseyK5.Cert.PsdT4_2_Chk
public import RamseyK5.Cert.PsdT4_3
public import RamseyK5.Cert.PsdT4_3_Chk
public import RamseyK5.Cert.PsdT4_4
public import RamseyK5.Cert.PsdT4_4_Chk
public import RamseyK5.Cert.PsdT4_5
public import RamseyK5.Cert.PsdT4_5_Chk
public import RamseyK5.Cert.PsdT4_6
public import RamseyK5.Cert.PsdT4_6_Chk
public import RamseyK5.Cert.PsdT6_0
public import RamseyK5.Cert.PsdT6_1
public import RamseyK5.Cert.PsdT6_2
public import RamseyK5.Cert.PsdT6_3
public import RamseyK5.Cert.PsdT6_4
public import RamseyK5.Cert.PsdT6_5
public import RamseyK5.Cert.PsdT6_6
public import RamseyK5.Cert.PsdT6_7
public import RamseyK5.Cert.PsdT6_8
public import RamseyK5.Cert.PsdT6_9
public import RamseyK5.Cert.PsdT6_10
public import RamseyK5.Cert.PsdT6_11
public import RamseyK5.Cert.PsdT6_12
public import RamseyK5.Cert.PsdT6_13
public import RamseyK5.Cert.PsdT6_14
public import RamseyK5.Cert.PsdT6_15

@[expose] public section

namespace C89bRamseyK5.Cert

def QBITS : Nat := 64
def QSHIFT : Nat := 288230376151711744
def SCALE : Nat := 144000000000000000
def TARGET : Nat := 12290745600000000

theorem haut6_disj : ∀ τ, τ < rootMask6Arr.size → ∀ ρ ∈ allPerms6, ∀ τ', τ' < 78 →
    relabel6 (rootMask6Arr.getD τ 0) ρ = rootMask6Arr.getD τ' 0 → τ' = τ ∧ ρ ∈ aut6Arr.getD τ [] := by
  intro τ hτ ρ hρ τ' hτ' heq
  rw [hrm6_sz] at hτ
  rw [← hrm6_fn τ hτ, ← hrm6_fn τ' (by omega)] at heq
  rw [aut6Arr_getD τ hτ]
  by_cases h0 : τ < 39
  · exact haut6_disj_0 τ (by omega) h0 ρ hρ τ' hτ' heq
  · by_cases h1 : τ < 78
    · exact haut6_disj_1 τ (by omega) h1 ρ hρ τ' hτ' heq
    · by_cases h2 : τ < 117
      · exact haut6_disj_2 τ (by omega) h2 ρ hρ τ' hτ' heq
      · exact haut6_disj_3 τ (by omega) hτ ρ hρ τ' hτ' heq

def q4RowsArr : Array (List Nat) := #[b4_0_qRows, b4_1_qRows, b4_2_qRows, b4_3_qRows, b4_4_qRows, b4_5_qRows, b4_6_qRows]
def q4RowFn (τ i : Nat) : Nat :=
  match τ with
  | 0 => b4_0_qRow i
  | 1 => b4_1_qRow i
  | 2 => b4_2_qRow i
  | 3 => b4_3_qRow i
  | 4 => b4_4_qRow i
  | 5 => b4_5_qRow i
  | 6 => b4_6_qRow i
  | _ => 0
theorem hq4_len : ∀ τ, τ < 7 → (q4RowsArr.getD τ []).length = 272 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b4_0_qRows_len
  | 1, _ => exact b4_1_qRows_len
  | 2, _ => exact b4_2_qRows_len
  | 3, _ => exact b4_3_qRows_len
  | 4, _ => exact b4_4_qRows_len
  | 5, _ => exact b4_5_qRows_len
  | 6, _ => exact b4_6_qRows_len
  | _ + 7, hτ => omega
theorem hq4_fn : ∀ τ, τ < 7 → ∀ i, i < 272 → q4RowFn τ i = (q4RowsArr.getD τ []).getD i 0 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b4_0_qRow_eq
  | 1, _ => exact b4_1_qRow_eq
  | 2, _ => exact b4_2_qRow_eq
  | 3, _ => exact b4_3_qRow_eq
  | 4, _ => exact b4_4_qRow_eq
  | 5, _ => exact b4_5_qRow_eq
  | 6, _ => exact b4_6_qRow_eq
  | _ + 7, hτ => omega

def q6RowsArr : Array (List Nat) := #[b6_0_qRows, b6_1_qRows, b6_2_qRows, b6_3_qRows, b6_4_qRows, b6_5_qRows, b6_6_qRows, b6_7_qRows, b6_8_qRows, b6_9_qRows, b6_10_qRows, b6_11_qRows, b6_12_qRows, b6_13_qRows, b6_14_qRows, b6_15_qRows, b6_16_qRows, b6_17_qRows, b6_18_qRows, b6_19_qRows, b6_20_qRows, b6_21_qRows, b6_22_qRows, b6_23_qRows, b6_24_qRows, b6_25_qRows, b6_26_qRows, b6_27_qRows, b6_28_qRows, b6_29_qRows, b6_30_qRows, b6_31_qRows, b6_32_qRows, b6_33_qRows, b6_34_qRows, b6_35_qRows, b6_36_qRows, b6_37_qRows, b6_38_qRows, b6_39_qRows, b6_40_qRows, b6_41_qRows, b6_42_qRows, b6_43_qRows, b6_44_qRows, b6_45_qRows, b6_46_qRows, b6_47_qRows, b6_48_qRows, b6_49_qRows, b6_50_qRows, b6_51_qRows, b6_52_qRows, b6_53_qRows, b6_54_qRows, b6_55_qRows, b6_56_qRows, b6_57_qRows, b6_58_qRows, b6_59_qRows, b6_60_qRows, b6_61_qRows, b6_62_qRows, b6_63_qRows, b6_64_qRows, b6_65_qRows, b6_66_qRows, b6_67_qRows, b6_68_qRows, b6_69_qRows, b6_70_qRows, b6_71_qRows, b6_72_qRows, b6_73_qRows, b6_74_qRows, b6_75_qRows, b6_76_qRows, b6_77_qRows]
def q6RowFn (τ i : Nat) : Nat :=
  if τ < 78 then (if τ < 39 then (if τ < 19 then (if τ < 9 then (if τ < 4 then (if τ < 2 then (if τ < 1 then b6_0_qRow i else b6_1_qRow i) else (if τ < 3 then b6_2_qRow i else b6_3_qRow i)) else (if τ < 6 then (if τ < 5 then b6_4_qRow i else b6_5_qRow i) else (if τ < 7 then b6_6_qRow i else (if τ < 8 then b6_7_qRow i else b6_8_qRow i)))) else (if τ < 14 then (if τ < 11 then (if τ < 10 then b6_9_qRow i else b6_10_qRow i) else (if τ < 12 then b6_11_qRow i else (if τ < 13 then b6_12_qRow i else b6_13_qRow i))) else (if τ < 16 then (if τ < 15 then b6_14_qRow i else b6_15_qRow i) else (if τ < 17 then b6_16_qRow i else (if τ < 18 then b6_17_qRow i else b6_18_qRow i))))) else (if τ < 29 then (if τ < 24 then (if τ < 21 then (if τ < 20 then b6_19_qRow i else b6_20_qRow i) else (if τ < 22 then b6_21_qRow i else (if τ < 23 then b6_22_qRow i else b6_23_qRow i))) else (if τ < 26 then (if τ < 25 then b6_24_qRow i else b6_25_qRow i) else (if τ < 27 then b6_26_qRow i else (if τ < 28 then b6_27_qRow i else b6_28_qRow i)))) else (if τ < 34 then (if τ < 31 then (if τ < 30 then b6_29_qRow i else b6_30_qRow i) else (if τ < 32 then b6_31_qRow i else (if τ < 33 then b6_32_qRow i else b6_33_qRow i))) else (if τ < 36 then (if τ < 35 then b6_34_qRow i else b6_35_qRow i) else (if τ < 37 then b6_36_qRow i else (if τ < 38 then b6_37_qRow i else b6_38_qRow i)))))) else (if τ < 58 then (if τ < 48 then (if τ < 43 then (if τ < 41 then (if τ < 40 then b6_39_qRow i else b6_40_qRow i) else (if τ < 42 then b6_41_qRow i else b6_42_qRow i)) else (if τ < 45 then (if τ < 44 then b6_43_qRow i else b6_44_qRow i) else (if τ < 46 then b6_45_qRow i else (if τ < 47 then b6_46_qRow i else b6_47_qRow i)))) else (if τ < 53 then (if τ < 50 then (if τ < 49 then b6_48_qRow i else b6_49_qRow i) else (if τ < 51 then b6_50_qRow i else (if τ < 52 then b6_51_qRow i else b6_52_qRow i))) else (if τ < 55 then (if τ < 54 then b6_53_qRow i else b6_54_qRow i) else (if τ < 56 then b6_55_qRow i else (if τ < 57 then b6_56_qRow i else b6_57_qRow i))))) else (if τ < 68 then (if τ < 63 then (if τ < 60 then (if τ < 59 then b6_58_qRow i else b6_59_qRow i) else (if τ < 61 then b6_60_qRow i else (if τ < 62 then b6_61_qRow i else b6_62_qRow i))) else (if τ < 65 then (if τ < 64 then b6_63_qRow i else b6_64_qRow i) else (if τ < 66 then b6_65_qRow i else (if τ < 67 then b6_66_qRow i else b6_67_qRow i)))) else (if τ < 73 then (if τ < 70 then (if τ < 69 then b6_68_qRow i else b6_69_qRow i) else (if τ < 71 then b6_70_qRow i else (if τ < 72 then b6_71_qRow i else b6_72_qRow i))) else (if τ < 75 then (if τ < 74 then b6_73_qRow i else b6_74_qRow i) else (if τ < 76 then b6_75_qRow i else (if τ < 77 then b6_76_qRow i else b6_77_qRow i))))))) else 0
theorem hq6_len : ∀ τ, τ < 78 → (q6RowsArr.getD τ []).length = 64 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b6_0_qRows_len
  | 1, _ => exact b6_1_qRows_len
  | 2, _ => exact b6_2_qRows_len
  | 3, _ => exact b6_3_qRows_len
  | 4, _ => exact b6_4_qRows_len
  | 5, _ => exact b6_5_qRows_len
  | 6, _ => exact b6_6_qRows_len
  | 7, _ => exact b6_7_qRows_len
  | 8, _ => exact b6_8_qRows_len
  | 9, _ => exact b6_9_qRows_len
  | 10, _ => exact b6_10_qRows_len
  | 11, _ => exact b6_11_qRows_len
  | 12, _ => exact b6_12_qRows_len
  | 13, _ => exact b6_13_qRows_len
  | 14, _ => exact b6_14_qRows_len
  | 15, _ => exact b6_15_qRows_len
  | 16, _ => exact b6_16_qRows_len
  | 17, _ => exact b6_17_qRows_len
  | 18, _ => exact b6_18_qRows_len
  | 19, _ => exact b6_19_qRows_len
  | 20, _ => exact b6_20_qRows_len
  | 21, _ => exact b6_21_qRows_len
  | 22, _ => exact b6_22_qRows_len
  | 23, _ => exact b6_23_qRows_len
  | 24, _ => exact b6_24_qRows_len
  | 25, _ => exact b6_25_qRows_len
  | 26, _ => exact b6_26_qRows_len
  | 27, _ => exact b6_27_qRows_len
  | 28, _ => exact b6_28_qRows_len
  | 29, _ => exact b6_29_qRows_len
  | 30, _ => exact b6_30_qRows_len
  | 31, _ => exact b6_31_qRows_len
  | 32, _ => exact b6_32_qRows_len
  | 33, _ => exact b6_33_qRows_len
  | 34, _ => exact b6_34_qRows_len
  | 35, _ => exact b6_35_qRows_len
  | 36, _ => exact b6_36_qRows_len
  | 37, _ => exact b6_37_qRows_len
  | 38, _ => exact b6_38_qRows_len
  | 39, _ => exact b6_39_qRows_len
  | 40, _ => exact b6_40_qRows_len
  | 41, _ => exact b6_41_qRows_len
  | 42, _ => exact b6_42_qRows_len
  | 43, _ => exact b6_43_qRows_len
  | 44, _ => exact b6_44_qRows_len
  | 45, _ => exact b6_45_qRows_len
  | 46, _ => exact b6_46_qRows_len
  | 47, _ => exact b6_47_qRows_len
  | 48, _ => exact b6_48_qRows_len
  | 49, _ => exact b6_49_qRows_len
  | 50, _ => exact b6_50_qRows_len
  | 51, _ => exact b6_51_qRows_len
  | 52, _ => exact b6_52_qRows_len
  | 53, _ => exact b6_53_qRows_len
  | 54, _ => exact b6_54_qRows_len
  | 55, _ => exact b6_55_qRows_len
  | 56, _ => exact b6_56_qRows_len
  | 57, _ => exact b6_57_qRows_len
  | 58, _ => exact b6_58_qRows_len
  | 59, _ => exact b6_59_qRows_len
  | 60, _ => exact b6_60_qRows_len
  | 61, _ => exact b6_61_qRows_len
  | 62, _ => exact b6_62_qRows_len
  | 63, _ => exact b6_63_qRows_len
  | 64, _ => exact b6_64_qRows_len
  | 65, _ => exact b6_65_qRows_len
  | 66, _ => exact b6_66_qRows_len
  | 67, _ => exact b6_67_qRows_len
  | 68, _ => exact b6_68_qRows_len
  | 69, _ => exact b6_69_qRows_len
  | 70, _ => exact b6_70_qRows_len
  | 71, _ => exact b6_71_qRows_len
  | 72, _ => exact b6_72_qRows_len
  | 73, _ => exact b6_73_qRows_len
  | 74, _ => exact b6_74_qRows_len
  | 75, _ => exact b6_75_qRows_len
  | 76, _ => exact b6_76_qRows_len
  | 77, _ => exact b6_77_qRows_len
  | _ + 78, hτ => omega
theorem hq6_fn : ∀ τ, τ < 78 → ∀ i, i < 64 → q6RowFn τ i = (q6RowsArr.getD τ []).getD i 0 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b6_0_qRow_eq
  | 1, _ => exact b6_1_qRow_eq
  | 2, _ => exact b6_2_qRow_eq
  | 3, _ => exact b6_3_qRow_eq
  | 4, _ => exact b6_4_qRow_eq
  | 5, _ => exact b6_5_qRow_eq
  | 6, _ => exact b6_6_qRow_eq
  | 7, _ => exact b6_7_qRow_eq
  | 8, _ => exact b6_8_qRow_eq
  | 9, _ => exact b6_9_qRow_eq
  | 10, _ => exact b6_10_qRow_eq
  | 11, _ => exact b6_11_qRow_eq
  | 12, _ => exact b6_12_qRow_eq
  | 13, _ => exact b6_13_qRow_eq
  | 14, _ => exact b6_14_qRow_eq
  | 15, _ => exact b6_15_qRow_eq
  | 16, _ => exact b6_16_qRow_eq
  | 17, _ => exact b6_17_qRow_eq
  | 18, _ => exact b6_18_qRow_eq
  | 19, _ => exact b6_19_qRow_eq
  | 20, _ => exact b6_20_qRow_eq
  | 21, _ => exact b6_21_qRow_eq
  | 22, _ => exact b6_22_qRow_eq
  | 23, _ => exact b6_23_qRow_eq
  | 24, _ => exact b6_24_qRow_eq
  | 25, _ => exact b6_25_qRow_eq
  | 26, _ => exact b6_26_qRow_eq
  | 27, _ => exact b6_27_qRow_eq
  | 28, _ => exact b6_28_qRow_eq
  | 29, _ => exact b6_29_qRow_eq
  | 30, _ => exact b6_30_qRow_eq
  | 31, _ => exact b6_31_qRow_eq
  | 32, _ => exact b6_32_qRow_eq
  | 33, _ => exact b6_33_qRow_eq
  | 34, _ => exact b6_34_qRow_eq
  | 35, _ => exact b6_35_qRow_eq
  | 36, _ => exact b6_36_qRow_eq
  | 37, _ => exact b6_37_qRow_eq
  | 38, _ => exact b6_38_qRow_eq
  | 39, _ => exact b6_39_qRow_eq
  | 40, _ => exact b6_40_qRow_eq
  | 41, _ => exact b6_41_qRow_eq
  | 42, _ => exact b6_42_qRow_eq
  | 43, _ => exact b6_43_qRow_eq
  | 44, _ => exact b6_44_qRow_eq
  | 45, _ => exact b6_45_qRow_eq
  | 46, _ => exact b6_46_qRow_eq
  | 47, _ => exact b6_47_qRow_eq
  | 48, _ => exact b6_48_qRow_eq
  | 49, _ => exact b6_49_qRow_eq
  | 50, _ => exact b6_50_qRow_eq
  | 51, _ => exact b6_51_qRow_eq
  | 52, _ => exact b6_52_qRow_eq
  | 53, _ => exact b6_53_qRow_eq
  | 54, _ => exact b6_54_qRow_eq
  | 55, _ => exact b6_55_qRow_eq
  | 56, _ => exact b6_56_qRow_eq
  | 57, _ => exact b6_57_qRow_eq
  | 58, _ => exact b6_58_qRow_eq
  | 59, _ => exact b6_59_qRow_eq
  | 60, _ => exact b6_60_qRow_eq
  | 61, _ => exact b6_61_qRow_eq
  | 62, _ => exact b6_62_qRow_eq
  | 63, _ => exact b6_63_qRow_eq
  | 64, _ => exact b6_64_qRow_eq
  | 65, _ => exact b6_65_qRow_eq
  | 66, _ => exact b6_66_qRow_eq
  | 67, _ => exact b6_67_qRow_eq
  | 68, _ => exact b6_68_qRow_eq
  | 69, _ => exact b6_69_qRow_eq
  | 70, _ => exact b6_70_qRow_eq
  | 71, _ => exact b6_71_qRow_eq
  | 72, _ => exact b6_72_qRow_eq
  | 73, _ => exact b6_73_qRow_eq
  | 74, _ => exact b6_74_qRow_eq
  | 75, _ => exact b6_75_qRow_eq
  | 76, _ => exact b6_76_qRow_eq
  | 77, _ => exact b6_77_qRow_eq
  | _ + 78, hτ => omega

def block0 : FlagBlock := ⟨0, 11, lut4Fn, packedMatToArray QBITS QSHIFT 11 b0_qRows⟩
def block2 : FlagBlock := ⟨2, 120, lut23Fn, packedMatToArray QBITS QSHIFT 120 b2_qRows⟩
def blocks4 : List FlagBlock := (List.range 7).map fun τ => mkBlock4 (rootMask4Arr.getD τ 0) lut42Fn (packedMatToArray QBITS QSHIFT 272 (q4RowsArr.getD τ []))
def blocks6 : List FlagBlock := (List.range 78).map fun τ => mkBlock6 (rootMask6Arr.getD τ 0) (packedMatToArray QBITS QSHIFT 64 (q6RowsArr.getD τ []))
def certF (g : Nat) : Int := evalBlock block0 g + evalBlock block2 g + evalBlockList blocks4 g + evalBlockList blocks6 g

def err0 : Nat := 11 * (famOverlapConst 0 * 27684 * 27684)
def err2 : Nat := 120 * (famOverlapConst 2 * 8435285 * 8435285)
def err4Fn (k : Nat) : Nat :=
  match k with
  | 0 => 272 * (famOverlapConst 4 * 21455972 * 21455972)
  | 1 => 272 * (famOverlapConst 4 * 24057199 * 24057199)
  | 2 => 272 * (famOverlapConst 4 * 63403759 * 63403759)
  | 3 => 272 * (famOverlapConst 4 * 47509988 * 47509988)
  | 4 => 272 * (famOverlapConst 4 * 68402459 * 68402459)
  | 5 => 272 * (famOverlapConst 4 * 32712519 * 32712519)
  | 6 => 272 * (famOverlapConst 4 * 32712520 * 32712520)
  | _ => 0
def errs4 : List Nat := (List.range 7).map err4Fn
def err6Fn (k : Nat) : Nat :=
  match k with
  | 0 => 64 * (famOverlapConst 6 * 325633 * 325633)
  | 1 => 64 * (famOverlapConst 6 * 286710 * 286710)
  | 2 => 64 * (famOverlapConst 6 * 6829304 * 6829304)
  | 3 => 64 * (famOverlapConst 6 * 28412270 * 28412270)
  | 4 => 64 * (famOverlapConst 6 * 242796 * 242796)
  | 5 => 64 * (famOverlapConst 6 * 296959 * 296959)
  | 6 => 64 * (famOverlapConst 6 * 6451621 * 6451621)
  | 7 => 64 * (famOverlapConst 6 * 39096876 * 39096876)
  | 8 => 64 * (famOverlapConst 6 * 436591 * 436591)
  | 9 => 64 * (famOverlapConst 6 * 104783485 * 104783485)
  | 10 => 64 * (famOverlapConst 6 * 597546 * 597546)
  | 11 => 64 * (famOverlapConst 6 * 66814127 * 66814127)
  | 12 => 64 * (famOverlapConst 6 * 58356844 * 58356844)
  | 13 => 64 * (famOverlapConst 6 * 192267619 * 192267619)
  | 14 => 64 * (famOverlapConst 6 * 820263 * 820263)
  | 15 => 64 * (famOverlapConst 6 * 57073134 * 57073134)
  | 16 => 64 * (famOverlapConst 6 * 564910 * 564910)
  | 17 => 64 * (famOverlapConst 6 * 861523 * 861523)
  | 18 => 64 * (famOverlapConst 6 * 437969 * 437969)
  | 19 => 64 * (famOverlapConst 6 * 167080364 * 167080364)
  | 20 => 64 * (famOverlapConst 6 * 110697638 * 110697638)
  | 21 => 64 * (famOverlapConst 6 * 127766633 * 127766633)
  | 22 => 64 * (famOverlapConst 6 * 28570599 * 28570599)
  | 23 => 64 * (famOverlapConst 6 * 11202774 * 11202774)
  | 24 => 64 * (famOverlapConst 6 * 211177898 * 211177898)
  | 25 => 64 * (famOverlapConst 6 * 125107588 * 125107588)
  | 26 => 64 * (famOverlapConst 6 * 34097093 * 34097093)
  | 27 => 64 * (famOverlapConst 6 * 213847325 * 213847325)
  | 28 => 64 * (famOverlapConst 6 * 27090942 * 27090942)
  | 29 => 64 * (famOverlapConst 6 * 132316385 * 132316385)
  | 30 => 64 * (famOverlapConst 6 * 19344988 * 19344988)
  | 31 => 64 * (famOverlapConst 6 * 65961460 * 65961460)
  | 32 => 64 * (famOverlapConst 6 * 40066606 * 40066606)
  | 33 => 64 * (famOverlapConst 6 * 39351942 * 39351942)
  | 34 => 64 * (famOverlapConst 6 * 174165 * 174165)
  | 35 => 64 * (famOverlapConst 6 * 30652084 * 30652084)
  | 36 => 64 * (famOverlapConst 6 * 80694189 * 80694189)
  | 37 => 64 * (famOverlapConst 6 * 62260289 * 62260289)
  | 38 => 64 * (famOverlapConst 6 * 150152743 * 150152743)
  | 39 => 64 * (famOverlapConst 6 * 79918811 * 79918811)
  | 40 => 64 * (famOverlapConst 6 * 591401 * 591401)
  | 41 => 64 * (famOverlapConst 6 * 4667652 * 4667652)
  | 42 => 64 * (famOverlapConst 6 * 124162201 * 124162201)
  | 43 => 64 * (famOverlapConst 6 * 214381865 * 214381865)
  | 44 => 64 * (famOverlapConst 6 * 116873913 * 116873913)
  | 45 => 64 * (famOverlapConst 6 * 35512866 * 35512866)
  | 46 => 64 * (famOverlapConst 6 * 286706357 * 286706357)
  | 47 => 64 * (famOverlapConst 6 * 192825618 * 192825618)
  | 48 => 64 * (famOverlapConst 6 * 671164 * 671164)
  | 49 => 64 * (famOverlapConst 6 * 182452413 * 182452413)
  | 50 => 64 * (famOverlapConst 6 * 74192636 * 74192636)
  | 51 => 64 * (famOverlapConst 6 * 375998 * 375998)
  | 52 => 64 * (famOverlapConst 6 * 17477318 * 17477318)
  | 53 => 64 * (famOverlapConst 6 * 20974738 * 20974738)
  | 54 => 64 * (famOverlapConst 6 * 23866831 * 23866831)
  | 55 => 64 * (famOverlapConst 6 * 84329004 * 84329004)
  | 56 => 64 * (famOverlapConst 6 * 256230664 * 256230664)
  | 57 => 64 * (famOverlapConst 6 * 111880046 * 111880046)
  | 58 => 64 * (famOverlapConst 6 * 167075916 * 167075916)
  | 59 => 64 * (famOverlapConst 6 * 616434 * 616434)
  | 60 => 64 * (famOverlapConst 6 * 150067010 * 150067010)
  | 61 => 64 * (famOverlapConst 6 * 160775223 * 160775223)
  | 62 => 64 * (famOverlapConst 6 * 34660906 * 34660906)
  | 63 => 64 * (famOverlapConst 6 * 279251 * 279251)
  | 64 => 64 * (famOverlapConst 6 * 52260076 * 52260076)
  | 65 => 64 * (famOverlapConst 6 * 217171495 * 217171495)
  | 66 => 64 * (famOverlapConst 6 * 131004442 * 131004442)
  | 67 => 64 * (famOverlapConst 6 * 50681494 * 50681494)
  | 68 => 64 * (famOverlapConst 6 * 35046140 * 35046140)
  | 69 => 64 * (famOverlapConst 6 * 178608102 * 178608102)
  | 70 => 64 * (famOverlapConst 6 * 188273890 * 188273890)
  | 71 => 64 * (famOverlapConst 6 * 231844793 * 231844793)
  | 72 => 64 * (famOverlapConst 6 * 100180233 * 100180233)
  | 73 => 64 * (famOverlapConst 6 * 696214 * 696214)
  | 74 => 64 * (famOverlapConst 6 * 209063 * 209063)
  | 75 => 64 * (famOverlapConst 6 * 67063152 * 67063152)
  | 76 => 64 * (famOverlapConst 6 * 810474 * 810474)
  | 77 => 64 * (famOverlapConst 6 * 123549511 * 123549511)
  | _ => 0
def errs6 : List Nat := (List.range 78).map err6Fn
def errTotal : Nat := err0 + err2 + sumListNat errs4 id + sumListNat errs6 id

theorem hpsd_cert : ∀ (n : Nat) (hn : 8 ≤ n) (c : Fin n → Fin n → Bool), IsSymmetric c →
    -(errTotal : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => certF (inducedMask8 (by omega) c φ)) := by
  intro n hn c hsym
  have h0 : -(err0 : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlock block0 (inducedMask8 (by omega) c φ)) :=
    evalBlock_lower_bound_of_packedKronecker hn c hsym 0 11 lut4Fn (Or.inl rfl) 48 11 27684 QBITS QSHIFT 11 b0_fwd b0_qRows b0_psd_chk
  have h2 : -(err2 : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlock block2 (inducedMask8 (by omega) c φ)) :=
    evalBlock_lower_bound_of_packedKronecker hn c hsym 2 120 lut23Fn (Or.inr (Or.inl rfl)) 56 120 8435285 QBITS QSHIFT 8 b2_fwd b2_qRows b2_psd_chk
  have h4 : -((sumListNat errs4 id : Nat) : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlockList blocks4 (inducedMask8 (by omega) c φ)) := by
    apply evalBlockList_lower_bound hn c blocks4 errs4 (by simp [blocks4, errs4])
    intro k hk
    simp only [blocks4, errs4, List.getElem_map, List.getElem_range, mkBlock4]
    match k, hk with
    | 0, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 0 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 21455972 QBITS QSHIFT 8 b4_0_fwd b4_0_qRows b4_0_psd_chk
    | 1, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 1 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 24057199 QBITS QSHIFT 8 b4_1_fwd b4_1_qRows b4_1_psd_chk
    | 2, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 2 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 63403759 QBITS QSHIFT 8 b4_2_fwd b4_2_qRows b4_2_psd_chk
    | 3, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 3 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 47509988 QBITS QSHIFT 8 b4_3_fwd b4_3_qRows b4_3_psd_chk
    | 4, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 4 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 68402459 QBITS QSHIFT 8 b4_4_fwd b4_4_qRows b4_4_psd_chk
    | 5, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 5 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 32712519 QBITS QSHIFT 8 b4_5_fwd b4_5_qRows b4_5_psd_chk
    | 6, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 6 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 64 272 32712520 QBITS QSHIFT 8 b4_6_fwd b4_6_qRows b4_6_psd_chk
    | _ + 7, hk => simp [blocks4] at hk; omega
  have h6 : -((sumListNat errs6 id : Nat) : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlockList blocks6 (inducedMask8 (by omega) c φ)) := by
    apply evalBlockList_lower_bound hn c blocks6 errs6 (by simp [blocks6, errs6])
    intro k hk
    simp only [blocks6, errs6, List.getElem_map, List.getElem_range, mkBlock6]
    match k, hk with
    | 0, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 0 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 325633 QBITS QSHIFT 8 b6_0_fwd b6_0_qRows b6_0_psd_chk
    | 1, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 1 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 286710 QBITS QSHIFT 8 b6_1_fwd b6_1_qRows b6_1_psd_chk
    | 2, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 2 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 64 6829304 QBITS QSHIFT 8 b6_2_fwd b6_2_qRows b6_2_psd_chk
    | 3, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 3 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 28412270 QBITS QSHIFT 8 b6_3_fwd b6_3_qRows b6_3_psd_chk
    | 4, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 4 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 242796 QBITS QSHIFT 8 b6_4_fwd b6_4_qRows b6_4_psd_chk
    | 5, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 5 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 296959 QBITS QSHIFT 8 b6_5_fwd b6_5_qRows b6_5_psd_chk
    | 6, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 6 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 64 6451621 QBITS QSHIFT 8 b6_6_fwd b6_6_qRows b6_6_psd_chk
    | 7, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 7 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 39096876 QBITS QSHIFT 8 b6_7_fwd b6_7_qRows b6_7_psd_chk
    | 8, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 8 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 436591 QBITS QSHIFT 8 b6_8_fwd b6_8_qRows b6_8_psd_chk
    | 9, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 9 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 104783485 QBITS QSHIFT 8 b6_9_fwd b6_9_qRows b6_9_psd_chk
    | 10, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 10 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 597546 QBITS QSHIFT 8 b6_10_fwd b6_10_qRows b6_10_psd_chk
    | 11, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 11 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 66814127 QBITS QSHIFT 8 b6_11_fwd b6_11_qRows b6_11_psd_chk
    | 12, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 12 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 58356844 QBITS QSHIFT 8 b6_12_fwd b6_12_qRows b6_12_psd_chk
    | 13, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 13 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 192267619 QBITS QSHIFT 8 b6_13_fwd b6_13_qRows b6_13_psd_chk
    | 14, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 14 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 820263 QBITS QSHIFT 8 b6_14_fwd b6_14_qRows b6_14_psd_chk
    | 15, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 15 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 57073134 QBITS QSHIFT 8 b6_15_fwd b6_15_qRows b6_15_psd_chk
    | 16, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 16 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 564910 QBITS QSHIFT 8 b6_16_fwd b6_16_qRows b6_16_psd_chk
    | 17, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 17 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 861523 QBITS QSHIFT 8 b6_17_fwd b6_17_qRows b6_17_psd_chk
    | 18, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 18 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 437969 QBITS QSHIFT 8 b6_18_fwd b6_18_qRows b6_18_psd_chk
    | 19, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 19 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 167080364 QBITS QSHIFT 8 b6_19_fwd b6_19_qRows b6_19_psd_chk
    | 20, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 20 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 110697638 QBITS QSHIFT 8 b6_20_fwd b6_20_qRows b6_20_psd_chk
    | 21, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 21 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 127766633 QBITS QSHIFT 8 b6_21_fwd b6_21_qRows b6_21_psd_chk
    | 22, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 22 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 28570599 QBITS QSHIFT 8 b6_22_fwd b6_22_qRows b6_22_psd_chk
    | 23, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 23 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 64 11202774 QBITS QSHIFT 8 b6_23_fwd b6_23_qRows b6_23_psd_chk
    | 24, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 24 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 211177898 QBITS QSHIFT 8 b6_24_fwd b6_24_qRows b6_24_psd_chk
    | 25, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 25 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 125107588 QBITS QSHIFT 8 b6_25_fwd b6_25_qRows b6_25_psd_chk
    | 26, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 26 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 34097093 QBITS QSHIFT 8 b6_26_fwd b6_26_qRows b6_26_psd_chk
    | 27, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 27 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 213847325 QBITS QSHIFT 8 b6_27_fwd b6_27_qRows b6_27_psd_chk
    | 28, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 28 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 27090942 QBITS QSHIFT 8 b6_28_fwd b6_28_qRows b6_28_psd_chk
    | 29, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 29 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 132316385 QBITS QSHIFT 8 b6_29_fwd b6_29_qRows b6_29_psd_chk
    | 30, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 30 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 19344988 QBITS QSHIFT 8 b6_30_fwd b6_30_qRows b6_30_psd_chk
    | 31, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 31 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 65961460 QBITS QSHIFT 8 b6_31_fwd b6_31_qRows b6_31_psd_chk
    | 32, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 32 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 40066606 QBITS QSHIFT 8 b6_32_fwd b6_32_qRows b6_32_psd_chk
    | 33, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 33 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 39351942 QBITS QSHIFT 8 b6_33_fwd b6_33_qRows b6_33_psd_chk
    | 34, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 34 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 174165 QBITS QSHIFT 8 b6_34_fwd b6_34_qRows b6_34_psd_chk
    | 35, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 35 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 30652084 QBITS QSHIFT 8 b6_35_fwd b6_35_qRows b6_35_psd_chk
    | 36, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 36 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 80694189 QBITS QSHIFT 8 b6_36_fwd b6_36_qRows b6_36_psd_chk
    | 37, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 37 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 62260289 QBITS QSHIFT 8 b6_37_fwd b6_37_qRows b6_37_psd_chk
    | 38, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 38 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 150152743 QBITS QSHIFT 8 b6_38_fwd b6_38_qRows b6_38_psd_chk
    | 39, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 39 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 79918811 QBITS QSHIFT 8 b6_39_fwd b6_39_qRows b6_39_psd_chk
    | 40, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 40 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 591401 QBITS QSHIFT 8 b6_40_fwd b6_40_qRows b6_40_psd_chk
    | 41, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 41 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 64 4667652 QBITS QSHIFT 8 b6_41_fwd b6_41_qRows b6_41_psd_chk
    | 42, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 42 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 124162201 QBITS QSHIFT 8 b6_42_fwd b6_42_qRows b6_42_psd_chk
    | 43, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 43 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 214381865 QBITS QSHIFT 8 b6_43_fwd b6_43_qRows b6_43_psd_chk
    | 44, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 44 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 116873913 QBITS QSHIFT 8 b6_44_fwd b6_44_qRows b6_44_psd_chk
    | 45, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 45 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 35512866 QBITS QSHIFT 8 b6_45_fwd b6_45_qRows b6_45_psd_chk
    | 46, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 46 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 64 286706357 QBITS QSHIFT 8 b6_46_fwd b6_46_qRows b6_46_psd_chk
    | 47, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 47 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 192825618 QBITS QSHIFT 8 b6_47_fwd b6_47_qRows b6_47_psd_chk
    | 48, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 48 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 671164 QBITS QSHIFT 8 b6_48_fwd b6_48_qRows b6_48_psd_chk
    | 49, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 49 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 182452413 QBITS QSHIFT 8 b6_49_fwd b6_49_qRows b6_49_psd_chk
    | 50, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 50 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 74192636 QBITS QSHIFT 8 b6_50_fwd b6_50_qRows b6_50_psd_chk
    | 51, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 51 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 375998 QBITS QSHIFT 8 b6_51_fwd b6_51_qRows b6_51_psd_chk
    | 52, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 52 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 17477318 QBITS QSHIFT 8 b6_52_fwd b6_52_qRows b6_52_psd_chk
    | 53, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 53 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 20974738 QBITS QSHIFT 8 b6_53_fwd b6_53_qRows b6_53_psd_chk
    | 54, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 54 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 23866831 QBITS QSHIFT 8 b6_54_fwd b6_54_qRows b6_54_psd_chk
    | 55, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 55 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 84329004 QBITS QSHIFT 8 b6_55_fwd b6_55_qRows b6_55_psd_chk
    | 56, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 56 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 256230664 QBITS QSHIFT 8 b6_56_fwd b6_56_qRows b6_56_psd_chk
    | 57, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 57 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 111880046 QBITS QSHIFT 8 b6_57_fwd b6_57_qRows b6_57_psd_chk
    | 58, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 58 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 167075916 QBITS QSHIFT 8 b6_58_fwd b6_58_qRows b6_58_psd_chk
    | 59, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 59 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 616434 QBITS QSHIFT 8 b6_59_fwd b6_59_qRows b6_59_psd_chk
    | 60, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 60 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 150067010 QBITS QSHIFT 8 b6_60_fwd b6_60_qRows b6_60_psd_chk
    | 61, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 61 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 160775223 QBITS QSHIFT 8 b6_61_fwd b6_61_qRows b6_61_psd_chk
    | 62, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 62 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 34660906 QBITS QSHIFT 8 b6_62_fwd b6_62_qRows b6_62_psd_chk
    | 63, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 63 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 279251 QBITS QSHIFT 8 b6_63_fwd b6_63_qRows b6_63_psd_chk
    | 64, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 64 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 52260076 QBITS QSHIFT 8 b6_64_fwd b6_64_qRows b6_64_psd_chk
    | 65, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 65 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 217171495 QBITS QSHIFT 8 b6_65_fwd b6_65_qRows b6_65_psd_chk
    | 66, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 66 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 131004442 QBITS QSHIFT 8 b6_66_fwd b6_66_qRows b6_66_psd_chk
    | 67, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 67 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 50681494 QBITS QSHIFT 8 b6_67_fwd b6_67_qRows b6_67_psd_chk
    | 68, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 68 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 35046140 QBITS QSHIFT 8 b6_68_fwd b6_68_qRows b6_68_psd_chk
    | 69, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 69 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 178608102 QBITS QSHIFT 8 b6_69_fwd b6_69_qRows b6_69_psd_chk
    | 70, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 70 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 188273890 QBITS QSHIFT 8 b6_70_fwd b6_70_qRows b6_70_psd_chk
    | 71, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 71 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 231844793 QBITS QSHIFT 8 b6_71_fwd b6_71_qRows b6_71_psd_chk
    | 72, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 72 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 100180233 QBITS QSHIFT 8 b6_72_fwd b6_72_qRows b6_72_psd_chk
    | 73, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 73 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 696214 QBITS QSHIFT 8 b6_73_fwd b6_73_qRows b6_73_psd_chk
    | 74, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 74 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 209063 QBITS QSHIFT 8 b6_74_fwd b6_74_qRows b6_74_psd_chk
    | 75, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 75 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 67063152 QBITS QSHIFT 8 b6_75_fwd b6_75_qRows b6_75_psd_chk
    | 76, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 76 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 64 810474 QBITS QSHIFT 8 b6_76_fwd b6_76_qRows b6_76_psd_chk
    | 77, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 77 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 64 123549511 QBITS QSHIFT 8 b6_77_fwd b6_77_qRows b6_77_psd_chk
    | _ + 78, hk => simp [blocks6] at hk; omega
  have hsum : sumListInt (injTuples n 8) (fun φ => certF (inducedMask8 (by omega) c φ)) =
      sumListInt (injTuples n 8) (fun φ => evalBlock block0 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlock block2 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlockList blocks4 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlockList blocks6 (inducedMask8 (by omega) c φ)) := by
    unfold certF; rw [sumListInt_add, sumListInt_add, sumListInt_add]
  rw [hsum]; unfold errTotal
  simp only [Int.natCast_add]
  have hmul : -((err0 : Int) + (err2 : Int) + (sumListNat errs4 id : Int) + (sumListNat errs6 id : Int)) * (falling n 7 : Int) =
      -(err0 : Int) * (falling n 7 : Int) + -(err2 : Int) * (falling n 7 : Int) +
      -(sumListNat errs4 id : Int) * (falling n 7 : Int) + -(sumListNat errs6 id : Int) * (falling n 7 : Int) := by grind
  rw [hmul]; omega

end C89bRamseyK5.Cert
end
