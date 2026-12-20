import Rule30.GridRevisitPhaseForkXorCheck

/-!
A phase-preserving plate receives the live tap's armed or high
pulse. Its own independent bit chooses XOR with zero or one.
The earlier charge remains in the outgoing pulse time. Three rest
tiles make the total shift, including the tap, half a clock period.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open HiddenTile.Fir (view)
open Bridge (Arrival)
open Ruler (frame)
open Fetch (Idle Signal Stock)

def Plate (x : Row) (j : Int) (p : Nat) (b : Bool) := Strip x (j-3579) 3579 (slab b p)
def pad : List Tile := [.rest,.rest,.rest]
def Tail (x : Row) (j : Int) (p : Nat) (b : Bool) := Plate x j p b ∧ Stock x (j-3579) p pad
def period (d : Bool) := 4097+34*(!d).toNat

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

theorem cycle (b : Bool) : ∀ p : Fin 34,
    slab b p.val<2^3579 ∧ eff (slab b p.val)=pair p.val ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      tick (2^3579*q.val+slab b p.val)%2^3579=slab b (p.val+1) := by
  cases b <;> decide +kernel

theorem parts (b : Bool) (p : Nat) :
    slab b p<2^3579 ∧ eff (slab b p)=pair p ∧
    ∀ q : Fin 4, eff q.val=pair p →
      tick (2^3579*q.val+slab b p)%2^3579=slab b (p+1) := by
  have e := cycle b ⟨p%34,by omega⟩
  dsimp only [slab,pair] at e ⊢
  rwa [Nat.mod_mod,show (p%34+1)%34=(p+1)%34 by omega] at e

variable {x y : Row} {j : Int} {p q t : Nat} {b d : Bool}

theorem Plate.wait (h : Plate x j p b) (a : Idle x j p t) :
    Plate (frame x t) j (p+t) b := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨v,f,e⟩ := (a t (by omega)).small
    have z := Pace.join (l:=3579) (ih (fun i l => a i (by omega))) f (parts b (p+t)).1
    exact z.next.trim (by decide) ((parts b (p+t)).2.2 v e)

theorem Plate.quiet (h : Plate x j p b) (a : Idle x j p t) :
    Idle x (j-3579) p t := by
  intro i l
  have z := h.wait (t:=i) (fun k e => a k (by omega))
  exact ⟨_,fun k m => z k (by omega),(parts b (p+i)).2.1⟩

theorem Plate.send (h : Plate x j 531 b) (r : Tap.Core x j d) :
    Signal x (j-3579) 531 (period d-1040) (d ^^ b) := by
  have a := Fetch.after_tap r
  have y := h.wait a.1
  rw [Plate,slab,a.2.2] at y
  have f : Packet.Has (view (frame x (Tap.delay d)) (j-3579)) 0
      (3579+(Tap.out d).width) (seed b d) := by
    have w := Pace.join (l:=3579) y a.2.1 (parts b (Tap.out d).phase).1
    intro i l
    rw [view,Int.zero_add]
    exact (w i l).symm
  obtain ⟨u,v⟩ := (Seven.begin f).advance (checked b d).2
  rw [Tap.plane,←Ruler.add] at u
  rw [Signal,show period d-1040+lag (d ^^ b)=Tap.delay d+cost b d by
    cases d <;> cases b <;> decide]
  refine ⟨?_,?_,by cases d <;> cases b <;> decide⟩
  · intro i l
    by_cases m : i<Tap.delay d
    · exact h.quiet a.1 i m
    refine ⟨Packet.evolve (seed b d) (i-Tap.delay d),?_,?_⟩
    · intro k z
      have y' := v (i-Tap.delay d) (by omega) k z
      rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega)] at y'
      exact y'
    have e := a.2.2
    rw [cleared (t:=i-Tap.delay d) (checked b d).1 (by omega),pair,pair,
      show ((Tap.out d).phase+(i-Tap.delay d))%34=(531+i)%34 by omega]
  intro i l
  have z := u i l
  rw [Int.zero_add] at z
  exact z.symm

theorem Tail.rephase (h : Tail x j p b) (l : p%34=q%34) : Tail x j q b := by
  refine ⟨?_,h.2.rephase l⟩
  rw [Plate,slab,←l]
  exact h.1

theorem Tail.congr (h : Tail x j p b) (l : ∀i<j,x i=y i) : Tail y j p b := by
  refine ⟨?_,h.2.congr (fun i m => l _ (by omega))⟩
  intro i e
  rw [←l _ (by omega)]
  exact h.1 i e

theorem Tail.wait (h : Tail x j p b) (a : Idle x j p t) :
    Tail (frame x t) j (p+t) b ∧ Idle x (j-4317) (p+72) t := by
  obtain ⟨u,v⟩ := h.2.wait (h.1.quiet a)
  rw [show width pad=738 by rfl,show j-3579-↑(738:Nat)=j-4317 by omega] at v
  exact ⟨⟨h.1.wait a,u⟩,v⟩

theorem Tail.send (h : Tail x j 531 b) (r : Tap.Core x j d) :
    Signal x (j-4317) 603 (period d-500) (d ^^ b) := by
  have a := h.1.send r
  have v := Fork.travel Fork.verified a h.2
  rw [show width pad=738 by rfl,show j-3579-↑(738:Nat)=j-4317 by omega,
    show result pad (out (d ^^ b))=out (d ^^ b) by cases d <;> cases b <;> decide,
    show duration pad (out (d ^^ b))=540 by cases d <;> cases b <;> decide,
    show period d-1040+lag (d ^^ b)+540=period d-500+lag (d ^^ b) by unfold period;omega] at v
  exact v

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
