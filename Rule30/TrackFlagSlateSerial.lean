import Rule30.TrackFlagSlateFold

/-! The receiver assembles a fixed sixteen-bit packet, most
significant bit first. No tick count or external delimiter is used. -/
namespace Rule30.TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2400000

structure Pipe (p : CTS.Program) where
  core : State p
  index : Fin 16
  value : Fin 65536

def ready (s : State p) : Pipe p := ⟨s,0,0⟩
def pull (z j : Nat) := decide (z/2^(15-j)%2=1)
def wire (n x i : Nat) := pull (packet n x (i/16)) (i%16)

def feed (r : Pipe p) (b : Bool) : Pipe p × Bool :=
  let z := 2*r.value.val+b.toNat
  if h : r.index.val<15 then
    (⟨r.core,⟨r.index.val+1,by omega⟩,⟨z%65536,Nat.mod_lt _ (by decide)⟩⟩,false)
  else
    let q := unpack r.core z
    (ready q,decide (z/2048=1 ∧ clean q))

variable {p : CTS.Program} {z i : Nat}

theorem pulled (z i : Nat) (v : i<16) :
    2*(z/2^(16-i))+(pull z i).toNat=z/2^(16-(i+1)) := by
  rw [pull,show 16-i=15-i+1 by omega,Nat.pow_succ,←Nat.div_div_eq_div_mul,
    show 16-(i+1)=15-i by omega]
  by_cases a : z/2^(15-i)%2=1 <;> simp [a] <;> omega

theorem buffered (f : Nat → Pipe p) (g : Nat → Bool)
    (u : z<4096) (a : f 0=ready (f 0).core)
    (h : ∀j,j<16 → feed (f j) (pull z j)=(f (j+1),g j)) (l : i<16) :
    (f i).core=(f 0).core ∧ (f i).index.val=i ∧ (f i).value.val=z/2^(16-i) ∧
      (i<15 → g i=false) := by
  have d : (f i).core=(f 0).core ∧ (f i).index.val=i ∧ (f i).value.val=z/2^(16-i) := by
    induction i with
    | zero =>
      have b : z/2^(16-0)=0 := Nat.div_eq_of_lt (by omega)
      rw [b]
      exact ⟨rfl,by rw [a];rfl,by rw [a];rfl⟩
    | succ i ih =>
      have v : i<16 := by omega
      obtain ⟨c,j,m⟩ := ih v
      have r := h _ v
      rw [feed,dif_pos (by omega),Prod.mk.injEq] at r
      rw [←r.1]
      have b := Nat.le_trans (Nat.div_le_self z (2^(16-(i+1)))) (Nat.le_of_lt u)
      simp only [c,j,m,pulled z i v,Nat.mod_eq_of_lt (by omega : z/2^(16-(i+1))<65536)]
      exact ⟨trivial,trivial,trivial⟩
  refine ⟨d.1,d.2.1,d.2.2,?_⟩
  intro m
  have r := h i l
  rw [feed,dif_pos (by omega),Prod.mk.injEq] at r
  exact r.2.symm

theorem complete (f : Nat → Pipe p) (g : Nat → Bool)
    (u : z<4096) (a : f 0=ready (f 0).core)
    (h : ∀j,j<16 → feed (f j) (pull z j)=(f (j+1),g j)) :
    let q := unpack (f 0).core z
    f 16=ready q ∧ (g 15=true ↔ z/2048=1 ∧ clean q) ∧ ∀j,j<15 → g j=false := by
  have b := buffered f g u a h (i:=15) (by decide)
  have r := h 15 (by decide)
  have x : 2*(z/2^(16-15))+(pull z 15).toNat=z := by
    rw [pulled z 15 (by decide)]
    simp
  rw [feed,dif_neg (by omega),b.2.2.1,x,b.1,Prod.mk.injEq] at r
  refine ⟨r.1.symm,?_,fun i l => (buffered f g u a h (i:=i) (by omega)).2.2.2 l⟩
  rw [←r.2,decide_eq_true_eq]

end Rule30.TrackFlag.Slate
