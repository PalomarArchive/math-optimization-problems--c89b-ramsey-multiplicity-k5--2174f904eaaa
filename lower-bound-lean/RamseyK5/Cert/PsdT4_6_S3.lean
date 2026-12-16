module

public import RamseyK5.Cert.PsdT4_6
public import RamseyK5.Cert.PsdT4_6_S1

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_6_psd_s3 : checkKroneckerPsdSlice 64 272 32712520 64 288230376151711744 8 272 102 34 b4_6_fwd b4_6_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
