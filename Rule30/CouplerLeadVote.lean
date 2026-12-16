import Rule30.CouplerLeadRead

/-! At a returned gate the warning is a physical coincidence test.
The startup direction of the Lookout table is unnecessary here. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}

def Socket (x : Row) (a : Int) :=
  Base x a 2 ∧ word x a 5=30 ∧ x (a+6)=true

def vote (u v r s t : Bool) := u && v && (r ^^ s) && !(r && t)

def result (x : Row) (a : Int) :=
  vote (x (a+5)) (x (a+7)) (x (a+8)) (x (a+9)) (x (a+10))

def term (w : Nat) := vote (w.testBit 5) (w.testBit 7) (w.testBit 8)
  (w.testBit 9) (w.testBit 10)

instance (w : Nat) : Decidable (late w) := by unfold late;infer_instance

set_option maxHeartbeats 4000000 in
private theorem voteTable : ∀v : Fin 2048,
    late v.val ↔ v.val%32=30 ∧ v.val.testBit 6=true ∧ term v.val=true := by
  decide +kernel

theorem interpret (h : Base x a 2) :
    Warning x a ↔ Socket x a ∧ result x a=true := by
  have g := voteTable ⟨word x a 11,short ..⟩
  dsimp only at g
  rw [show 32=2^5 by decide,Port.shrink _ _ _ _ (by decide),term,
    word_bit _ _ (show 6<11 by decide),word_bit _ _ (show 5<11 by decide),
    word_bit _ _ (show 7<11 by decide),word_bit _ _ (show 8<11 by decide),
    word_bit _ _ (show 9<11 by decide),word_bit _ _ (show 10<11 by decide)] at g
  rw [Warning,g,Socket,result]
  simp only [h,true_and,and_assoc]
  rfl

theorem Socket.high (h : Socket x a) : x (a+3)=true := by
  have f := word_bit x a (show 3<5 by decide)
  rw [h.2.1] at f
  exact f.symm.trans (by decide)

theorem Socket.ready (h : Socket x a) : Ready x a := by
  have e : word x a 4=14 := by rw [←crop x a 4,h.2.1]
  have p := word_bit x a (show 4<5 by decide)
  rw [h.2.1] at p
  have v : x (a+4)=true := p.symm.trans (by decide)
  have r : ¬fire x a := by rw [fire,e];simp [v,h.2.2]
  exact ⟨⟨h.1,.inr (.inr e)⟩,by simp [r,h.high],fun z => False.elim (r z)⟩

theorem Socket.driven (h : Socket x a) :
    run x 11 (a+3)=false ↔ result x a=true := by
  have d : word x a 11%32=30 :=
    (Port.shrink x a 11 5 (by decide)).trans h.2.1
  have g : ¬early (word x a 11) := by unfold early;omega
  rw [read h.ready h.high,contacts,codes,or_iff_right g]
  exact (interpret h.1).trans (and_iff_right h)

theorem lateVote (h : Ready x a) (w : ∀j<k+2,¬Low x a j) :
    let y := run x (11*(k+1))
    Low x a (k+2) ↔ Socket y a ∧ result y a=true :=
  (warning h w).trans (interpret (before h (fun j e => w j (by omega))).1.1)

end Rule30.Coupler.Wicket.Lead
