import Rule30.QueueDialWeftTwin
import Rule30.QueueDialWeftReject

/-! Exact moving-tap cross-section and conditional single-bit interventions. The undisturbed detector reads just site two on every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000


variable (u : Pairs)

def meeting (u : Pairs) := contact u (gap u)
def trial (u : Pairs) := Flare.Copy.flip (run (row u) (start u)) (tap u+↑(start u))

theorem inside :
    start u<meeting u ∧ (sameBits u=true → meeting u<visit u (rank u)) := by
  obtain ⟨a,b,c,d⟩ := date u (gap u) (by have := (enough u).1;omega) (Nat.le_refl _)
  exact ⟨by unfold meeting start;omega,d⟩

theorem phase :
    value u (gap u)=sameBits u ∧
    (value u (gap u)=true ↔ Lace.Mark.Stops u) ∧
    (alarm u ↔ value u (gap u)=true) := by
  rw [literal u _ (by have := (enough u).1;omega),fixed,equivalent]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

theorem carries :
    run (trial u) (meeting u-start u) (cell u (gap u))=(!sameBits u) := by
  have v : Rightmost (trial u) (run (row u) (start u)) (tap u+↑(start u)) := by
    refine ⟨by simp [trial,Flare.Copy.flip],?_⟩
    intro i h
    rw [trial,Flare.Copy.flip,if_neg (by omega)]
  have w := (v.after (meeting u-start u)).1
  have g := (inside u).1
  rw [←run_add,Nat.add_sub_of_le (by omega),
    show tap u+↑(start u)+↑(meeting u-start u:Nat)=cell u (gap u) by
      rw [headCell];unfold meeting at *;omega] at w
  change _≠value u (gap u) at w
  rw [(phase u).1] at w
  cases a : sameBits u <;> rw [a] at w <;> simp_all

private theorem aligned {x y : Row} {s t : Nat} {z : Int}
    (h : Rightmost (frame x s) y z) (l : s≤t) (r : Int) (g : z≤r) :
    Flare.Copy.flip (run x t) (z+↑t) (r+↑t)=frame y (t-s) r := by
  have h' := Ruler.front h (t-s)
  rw [←Ruler.add,Nat.add_sub_of_le l] at h'
  rw [Flare.Copy.flip]
  by_cases e : z=r
  · subst r
    rw [if_pos rfl]
    have a := h'.1
    unfold frame at *
    cases b : run x t (z+↑t) <;> cases c : run y (t-s) (z+↑(t-s:Nat)) <;> simp_all
  rw [if_neg (by omega)]
  exact h'.2 _ (by omega)

theorem normalized (r : Int) (g : tap u≤r) :
    altered u (gap u) (r+↑(meeting u))=frame (other u) (meeting u-start u) r := by
  rw [altered,headCell]
  exact aligned (x:=row u) (s:=start u) (t:=meeting u) (twin u).2.2 (Nat.le_of_lt (inside u).1) _ g

theorem unbounded (h : sameBits u=false) :
    (∀n,live bob (Lace.Mark.input u) n ∧ n≤visit u n) ∧
    (∀m,156≤m → m≤gap u → ∀n,rank u+contact u m≤n → ∀s v,
      ¬parse (layout u).runner s ((layout u).sample (contact u m) (cell u m) n) n v=true) := by
  have a (n : Nat) : live bob (Lace.Mark.input u) n :=
    Lace.Mark.through u n (fun e => False.elim (by have := (Lace.Mark.agrees u).mpr e;rw [h] at this;contradiction))
  have b (n : Nat) : n≤visit u n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have g : visit u n<visit u (n+1) := (layout u).rising _ _ (a (n+1)) (by omega)
      omega
  refine ⟨fun n => ⟨a n,b n⟩,?_⟩
  intro m l g n f
  exact rejected u m l g n (by omega) (a n) (by have := b n;omega)

theorem activeGain (g : ¬Lace.Mark.Stops u) :
    Quiet (trace (row u) 2) ∧
    Hit (column u (gap u)) (report u (gap u)) ∧ report u (gap u)≤due u+44 := by
  have h : sameBits u=false := Bool.eq_false_iff.mpr (mt (equivalent u).mp g)
  exact ⟨((route u).2.2 h).1,gain u _ (by have := (enough u).1;omega) (Nat.le_refl _) h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
