import Rule30.CouplerCellTable

/-! The same ten program cells can stay in service over any number
of low inputs. A high is necessary to exit this cycle. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}

def Loaded (x : Row) (a : Int) := Base x a 2 ∧ word x a 10=0x1aa
def Sleep (x : Row) (a : Int) (k : Nat) := ∀j<k,run x (22*j) (a+10)=false

theorem armed (h : Loaded x a) : Ready x a := by
  apply ready h.1
  rw [←Port.shrink x a 10 4 (by decide),h.2]

theorem lowKey (h : Loaded x a) (d : x (a+10)=false) : word x a 11=0x1aa := by
  have u := crop x a 10
  rw [h.2] at u
  have v := word_bit x a (show 10<11 by decide)
  rw [show (↑(10:Nat):Int)=10 by decide,d] at v
  have g : ∀w : Fin 2048,w.val%1024=0x1aa → w.val.testBit 10=false → w.val=0x1aa :=
    by decide +kernel
  exact g ⟨word x a 11,short ..⟩ u v

theorem reload (h : Loaded x a) (d : x (a+10)=false) :
    word (run x 11) a 12=0x88a ∧ Loaded (run x 22) a := by
  have v := transfer (by decide) (by decide) (by decide) up h.1 (lowKey h d)
  refine ⟨v.2,?_⟩
  rw [show 22=11+11 by decide,run_add]
  exact transfer (by decide) (by decide) (by decide) down v.1 v.2

theorem iterate (h : Loaded x a) (s : Sleep x a k) : Loaded (run x (22*k)) a := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (reload (ih (fun j l => s j (by omega))) (s k (by omega))).2

open Center.Masks (full_bit zeroes_bit)

theorem minimum (h : Loaded x a) (l : t<4) : ¬Low x a t := by
  have v := congrArg (fun z => z.testBit (word x a 18)) (lead ⟨t,l⟩)
  dsimp only at v
  rw [Nat.testBit_and,(blockAt (by decide)).mpr h.2,Bool.true_and] at v
  have g := (checked (x:=x) (a:=a) ⟨h.1,v⟩).2
  rw [one,Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    zeroes_bit (by decide) (short ..),word_bit _ _ (by decide)] at g
  intro u
  rw [Low] at u
  rw [show (↑(3:Nat):Int)=3 by decide,u] at g
  contradiction

theorem protectedTime (h : Loaded x a) (s : Sleep x a k) (l : t<2*k+4) :
    ¬Low x a t := by
  by_cases u : t<4
  · exact minimum h u
  let j := min k (t/2)
  have f := iterate h (k:=j) (fun e v => s e (by unfold j at v;omega))
  have y := minimum f (t:=t-2*j) (by unfold j;omega)
  rw [Low,←run_add,show 22*j+11*(t-2*j)=11*t by unfold j;omega] at y
  exact y

theorem silent (h : Loaded x a) (s : ∀j,run x (22*j) (a+10)=false) (r : i+14≤a) :
    ¬Reports x i := by
  rw [occurs (armed h) r]
  rintro ⟨j,l⟩
  exact protectedTime h (k:=j) (fun e _ => s e) (by omega) l

end Rule30.Coupler.Wicket.Cell
