import Rule30.DoubleRelayBobbinTrackPostFoldbackPair

/-! A signed obstruction to two doublings with a single intervening
step. Each label is a level and an orientation modulo eight. The only
level-preserving motions are rigid rotations of the orientation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

structure Group where
  z : Pair
  w : Pair
  u : Pair
  v : Pair
  q : Fin 4
  r : Fin 4

def swap (s : Group) : Group := ⟨s.w,s.z,s.v,s.u,s.r,s.q⟩

def west (b : Bool) (s : Group) : Group :=
  let z := prev b s.z
  let w := prev b s.w
  let u := prev z.1 s.u
  let v := prev w.1 s.v
  ⟨z,w,u,v,change u.1 s.q,change v.1 s.r⟩

def valid (s : Group) : Prop :=
  shape s.z s.w≠3 ∧ s.q≠3 ∧ s.r≠3

instance (s : Group) : Decidable (valid s) := by unfold valid; infer_instance

/-- Little-endian bytes indexed by three comparison classes and two
two-bit states. Recomputed from the graph in the Python replay. -/
def labels : Nat :=
  71703387254891770805725761678136977495014232087880055521759688961010936972595148404512343039768683648004058528140895207004560837133241337182266492639407085682476315725603616831369650686500512264396106261357141922627774596749264436791529755978725349273034514873138024624691290919928518903589503497918035148456089105113348568297393072112676754563913759197836663568958598629521350637924845163109824582678586542031316911894006583396358828671489986979832007322678786258840042552957876169451288838869107496250995154751684322424946609403659360437531905428156851874145520768720334899796918565317965039416419591751450603211044458186731278596255748529037188266581127724804293162053949662056242082034490216646562384844077807137914765505326819562404782119750644331531518333655623269927737783652434567838852518741944112525597971801060883193908995995607997233258187833846333796345884168275731207490575632914577631657673458350059547333004559895113889730270043560656095741670400166027599914765501205345218643095004617082256379976223968851772693310743814304

def index (s : Group) : Nat :=
  ((((shape s.z s.w).val*4+key s.u)*4+key s.v)*3+s.q.val)*3+s.r.val

def byte (s : Group) : Nat :=
  (labels >>> (8*index (if key s.z<key s.w then s else swap s)))%256

def height (s : Group) := byte s / 8
def face (s : Group) := (byte s + (if key s.z<key s.w then 0 else 4))%8

def lower (s t : Group) : Prop :=
  height t < height s ∨ (height t=height s ∧ face t=(face s+height s%2)%8)

instance (s t : Group) : Decidable (lower s t) := by unfold lower;infer_instance

theorem table (s : Group) (b : Bool) (v : valid s) (u : valid (west b s)) :
    lower s (west b s) := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩,⟨m,n⟩,⟨a,c⟩,q,r⟩ := s
  revert v u
  cases i <;> cases j <;> cases k <;> cases l <;>
    revert m n a c q r b <;> decide +kernel

theorem orient {s : Group} (v : valid s) :
    height (swap s)=height s ∧ face (swap s)≠face s := by
  have e : key s.z≠key s.w := by
    have h : ∀i j k l : Bool,shape (i,j) (k,l)≠3 → key (i,j)≠key (k,l) := by decide +kernel
    exact h _ _ _ _ v.1
  have l : byte (swap s)=byte s := by
    rw [byte,byte]
    have z : swap (swap s)=s := rfl
    change (labels >>> (8*index (if key s.w<key s.z then swap s else swap (swap s))))%256=_
    rw [z]
    split <;> split <;> first | rfl | omega
  rw [height,height,face,face,l]
  refine ⟨rfl,?_⟩
  change (byte s + (if key s.w<key s.z then 0 else 4))%8≠_
  split <;> split <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
