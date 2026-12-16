import Rule30.CompassQueueFlareMillTwo
import Rule30.CompassQueueFlareMillFront

/-!
For two marked endpoint blocks, the same physical report can mean
opposite answers. This is an obstruction to extending the literal
first-operand layout, including arbitrary auxiliary edits beyond
the shrinking boundary during transmission.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Two
set_option Elab.async false

def endpoints (m : Nat) (a b : Bool) :=
  suffix++((a::suffix)++(copies (m+1)++(b::suffix)))

variable {m i : Nat} {w : Word}

theorem lowLow (m : Nat) : endpoints m false false=live (m+2) := by
  rw [endpoints,liveEq,show (false::suffix)=ordinary by rfl,
    show copies (m+1)++ordinary=copies (m+2) from copiesJoin (m+1) 1]
  rfl

theorem highLow (m : Nat) : endpoints m true false=input (m+2) 0 := by
  rw [endpoints,input,queue,if_pos (by omega),Nat.sub_zero,
    show copies (m+1)++(false::suffix)=copies (m+2) from copiesJoin (m+1) 1]
  rfl

theorem lowHigh (m : Nat) : endpoints m false true=input (m+2) (m+2) := by
  rw [endpoints,input,queue,if_pos (Nat.le_refl _),Nat.sub_self,
    show copies 0=[] by rfl,List.append_nil,←List.append_assoc (false::suffix)]
  rfl

theorem xor (m : Nat) (r : m%5=0 ∨ m%5=1) (a b : Bool) :
    ends (endpoints m a b) ↔ a≠b := by
  cases a <;> cases b
  · rw [lowLow]
    exact iff_of_false (fun ⟨t,h⟩ => quiet _ t h) (by decide)
  · rw [lowHigh]
    exact iff_of_true ((language (by omega : m+2≤m+2+1)).mpr (Nat.le_refl _)) (by decide)
  · rw [highLow]
    exact iff_of_true ((language (by omega : 0≤m+2+1)).mpr (Nat.zero_le _)) (by decide)
  change ends (both m) ↔ _
  rw [classification];simp;omega

theorem starts (e : width w=m) (h : w[4]?=some true) :
    Station (code.row w) (last m 0) := by
  rw [encoded,e]
  intro q l
  have f := (covered (Nat.zero_le m)).2
  have b : number m q=0 := by unfold number slot point;omega
  simp only [image,b,Nat.zero_le,true_and,show index 0=4 by rfl,h]
  by_cases u : q=slot m 0
  · rw [if_pos u,Bell.Crest.Scan.Relay.field,if_pos (by unfold slot point at u;omega)];rfl
  rw [if_neg u,idle,if_pos (by omega),Bell.Crest.Scan.Relay.field,
    if_neg (by unfold slot point at u;omega)]
  split
  · rename_i h
    rw [same (j:=60) (by unfold base at *;omega)]
    decide
  exact same (by unfold base;omega)

theorem loaded (m : Nat) : Station (code.row (both m)) (last (m+2) 0) := by
  exact starts (by rw [width,length];omega) rfl

theorem obstruction (m : Nat) (r : m%5=0 ∨ m%5=1) :
    let n := m+2
    let hit := input n 0
    let stuck := both m
    let T := stamp (finish n 0)
    ends hit ∧ ¬ends stuck ∧
    First (double (trace (code.row stuck) 2)) T ∧
    (∀ t≤T,∀ j≤(2:Int),run (code.row stuck) t j=run (code.row hit) t j) ∧
    (∀ y : Nat → Row, Front y (last n 0) →
      First (double (fun t => y t 2)) T ∧
      ∀ t≤T,∀ j≤(2:Int),y t j=run (code.row hit) t j) := by
  have f := station (Nat.zero_le (m+2))
  have g := loaded m
  dsimp only
  rw [sync]
  exact ⟨(language (by omega : 0≤m+2+1)).mpr (Nat.zero_le _),
    fun b => by have := (classification m).mp b;omega,g.pair,
    fun _ a _ e => g.front.agree f.front a e,
    fun _ h => ⟨protectedReport f h,fun _ a _ e => h.agree f.front a e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Two
