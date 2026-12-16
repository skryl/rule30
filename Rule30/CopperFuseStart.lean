import Rule30.CopperFusePlate

/-! Invert only the all-high logical input. The common upper rays carry
the Flag clock and program. The two independent inputs occupy separate sites. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
variable (q : Setup) (a b : Bool)

def standby :=
  Edge.rewind (plate q.k true true) (29-↑(offset q.k)+↑(lag q.k)) (span q)
def start : Row := fun i =>
  if i=pin q then a else if i=pin q-2 then !b else standby q i

theorem restored : run (standby q) (span q)=plate q.k true true :=
  (Edge.restored (stopped q.k true true) _).1

theorem initialPair : start q a b (pin q)=a ∧ start q a b (pin q-2)=(!b) := by
  simp [start,show pin q-2≠pin q by omega]

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem finite (i : Int) (l : roof q<i) : standby q i=false :=
  bounded (stopped q.k true true) (span q) i (by
    rw [←Flag.sum];unfold Flag.roof at l;omega)

theorem above (i : Int) (h : pin q<i) : standby q i=Flag.start q true i := by
  have z : Edge.Finite (standby q) := ⟨_,finite q⟩
  have v : Edge.Finite (Flag.start q true) := ⟨_,Flag.support q true⟩
  apply Edge.previous (a:=i) (t:=span q) z v _ i (Int.le_refl _)
  intro j l
  rw [frame,frame,restored,Flag.idle,Flag.restored,plate,if_neg (by unfold Flag.pin at h;omega)]

theorem upright (i : Int) (h : pin q<i) : start q a b i=Flag.start q true i := by
  rw [start,if_neg (by omega),if_neg (by omega),above _ _ h]

theorem support (i : Int) (l : roof q<i) : start q a b i=false := by
  rw [upright _ _ _ _ (by have := Flag.strict q;omega),Flag.support _ _ _ l]

theorem left : Lower (start q a b) (west q) 2 := by
  have h : Lower (run (standby q) (span q)) 0 2 := by rw [restored];exact (ready _ _ _).1
  intro i
  rw [start,if_neg (by unfold Flag.west Flag.pin;omega),
    if_neg (by unfold Flag.west Flag.pin;omega)]
  exact Copper.rewound h i

theorem literal : Top (start q a b) (header q) Flag.raw := by
  intro i
  rw [upright _ _ _ _ (by have := Flag.strict q;omega),Flag.literal]

end Rule30.Copper.Fuse
