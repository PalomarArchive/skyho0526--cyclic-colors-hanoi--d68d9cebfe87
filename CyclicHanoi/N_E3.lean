module

public import CyclicHanoi.CertRaySum

@[expose] public section

namespace CyclicHanoi

-- E3
theorem raySum_table :
    reduceDist (modelMatrix raySum) raySum.z = modelMatrix (paramStep raySum) :=
  CertRaySum.exactDistances

end CyclicHanoi
