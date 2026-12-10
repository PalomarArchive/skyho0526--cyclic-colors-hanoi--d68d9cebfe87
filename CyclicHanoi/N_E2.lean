module

public import CyclicHanoi.CertRay2

@[expose] public section

namespace CyclicHanoi

-- E2
theorem ray2_table :
    reduceDist (modelMatrix (rays 2)) (rays 2).z = modelMatrix (paramStep (rays 2)) :=
  CertRay2.exactDistances

end CyclicHanoi
