module

public import RamseyK5.Cert.PsdT4_2
public import RamseyK5.Cert.PsdT4_2_S1

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_2_psd_s3 : checkKroneckerPsdSlice 64 272 63403759 64 288230376151711744 8 272 102 34 b4_2_fwd b4_2_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
