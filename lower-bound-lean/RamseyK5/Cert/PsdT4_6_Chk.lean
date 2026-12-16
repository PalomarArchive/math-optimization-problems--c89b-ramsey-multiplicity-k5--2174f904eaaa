module

public import RamseyK5.Cert.PsdT4_6_S0
public import RamseyK5.Cert.PsdT4_6_S1
public import RamseyK5.Cert.PsdT4_6_S2
public import RamseyK5.Cert.PsdT4_6_S3
public import RamseyK5.Cert.PsdT4_6_S4
public import RamseyK5.Cert.PsdT4_6_S5
public import RamseyK5.Cert.PsdT4_6_S6
public import RamseyK5.Cert.PsdT4_6_S7

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_6_psd_chk : checkKroneckerPsdPacked 64 272 32712520 64 288230376151711744 8 272 b4_6_fwd b4_6_qRows = true := by
  have h0 := b4_6_psd_s0
  have h1 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 68 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 34 34 b4_6_fwd b4_6_qRows h0 b4_6_psd_s1
  have h2 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 102 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 68 34 b4_6_fwd b4_6_qRows h1 b4_6_psd_s2
  have h3 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 136 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 102 34 b4_6_fwd b4_6_qRows h2 b4_6_psd_s3
  have h4 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 170 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 136 34 b4_6_fwd b4_6_qRows h3 b4_6_psd_s4
  have h5 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 204 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 170 34 b4_6_fwd b4_6_qRows h4 b4_6_psd_s5
  have h6 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 238 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 204 34 b4_6_fwd b4_6_qRows h5 b4_6_psd_s6
  have h7 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 0 272 b4_6_fwd b4_6_qRows = true :=
    checkKroneckerPsdSlice_join 64 272 32712520 64 288230376151711744 8 272 0 238 34 b4_6_fwd b4_6_qRows h6 b4_6_psd_s7
  exact checkKroneckerPsdPacked_of_full_slice 64 272 32712520 64 288230376151711744 8 272 b4_6_fwd b4_6_qRows h7

end C89bRamseyK5.Cert
end
