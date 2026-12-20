import Rule30.HiddenFollowReturnPhase

/-!
Gate seven accepts a literal address switch separate from the next
hidden symbol. Its return computes XNOR at the switch itself. On a
leading zero the choice also changes the time of every subsequent
relay passage by 17 ticks.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x : Row} {j : Int} {b : Bool} {w : Data}

structure Before (x : Row) (j : Int) (w : Data) (b : Bool) : Prop where
  cold : Cold x j w 50
  hot : (Relay.table b 50).On x j

theorem Before.region (h : Before x j w b) :
    Strip x (j-78) (78+(Relay.table b 50).bits) (field b (w 0) 50) := by
  have q := adequate b ⟨7,by decide⟩
  rw [show phase ((⟨7,by decide⟩ : Fin 11).val)=50 by rfl] at q
  have l : bottom (w 0) 50<2^78 := Nat.mod_lt _ (by decide)
  exact Pace.join (x:=x) (j:=j) (k:=(Relay.table b 50).bits) (l:=78)
    (u:=bottom (w 0) 50) (v:=(Relay.table b 50).low) (lower h.cold) (common q h.hot) l

theorem Before.ready (h : Before x j w b) : Ready x (j+13) true (w 0) := by
  obtain ⟨l,u⟩ := here b (w 0)
  have z := cone h.region 44 65 l
  rw [u,show j-78+↑(44:Nat)=j+13-47 by omega] at z
  exact z

theorem Before.high (h : Before x j w b) : put x (j+13) true=x := by
  have v := h.ready.input
  funext i
  rw [put]
  split
  · subst i;exact v.symm
  rfl

theorem front : ∀ b,
    Cascade.change (field b false 50) 91 false%2^109=0x159d6326e75ac9b9d6b26e75ac9b := by
  decide +kernel

theorem Before.shorter (h : Before x j w b) (c : w 0=false) :
    Warm (frame (put x (j+13) false) 69) (j-78) (Relay.tail w) := by
  have q := h.region
  rw [c] at q
  have d := Cascade.edit q 91 false
  rw [show j-78+↑(91:Nat)=j+13 by omega] at d
  have l := (here b false).1
  apply fast
  · intro i li
    rw [put,if_neg (by omega)]
    exact nextBlock h.cold i li
  exact ⟨_,List.mem_singleton_self _,d.trim l (front b)⟩

def arrival (a : Bool) := 69+17*a.toNat

theorem Before.branch (h : Before x j w b) (c : w 0=false) (a : Bool) :
    Warm (frame (put x (j+13) a) (arrival a)) (j-78) (Relay.tail w) := by
  cases a with
  | false => exact h.shorter c
  | true =>
    rw [h.high]
    have q := (complete h.cold h.hot (by decide)).next
    rw [←Ruler.add] at q
    exact q

theorem Before.forever (h : Before x j w b) (c : w 0=false) (a : Bool) (n : Nat) :
    Warm (frame (put x (j+13) a) (arrival a+68*n)) (j-78-78*↑n)
      (fun k => w (k+n+1)) := by
  rw [Ruler.add]
  exact (h.branch c a).travel n

end Rule30.HiddenFollow.Loop
