import Rule30.TrackSpoolHeraldSweep

/-! Exact classification and resumption after one full compiler
command. The monitor never needs to be reset at the boundary. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {P u : Word} {s : Mode} {h : Nat}

theorem visit (ne : P≠[]) (a : s≠hit) (l : u.length%2^(h+2)=2^h)
    {b : Bool} (t : u[2^(h+1)]?=some b) :
    watch s (cfg P false u) (clock P u (h+2))=if b then armed else hit := by
  let n := u.length/2^(h+2)
  have e : u.length=2^h*(4*n+1) := by
    have k : 2^(h+2)*n+2^h=u.length := by rw [←l];exact Nat.div_add_mod _ _
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←k,Nat.pow_add]
  obtain ⟨v,g,_,d⟩ := half_selection P u h n e
  have q : v[1]?=some b := by
    rw [d,Nat.mul_one,←Nat.pow_succ,t]
  have f := firstLow P u h n a e
  have r := Weave.Machine.reached (Track.machine P) (false,u) (h+1)
  rw [g] at r
  rw [clock,Weave.clock,Weave.Machine.simulated,g,add]
  rw [clock,cfg] at f
  rw [cfg,f,r]
  obtain ⟨x,y,z,eq⟩ : ∃x y z,v=x::y::z := by
    match v with
    | [] | [_] => simp at q
    | x::y::z => exact ⟨x,y,z,rfl⟩
  rw [eq] at q ⊢
  have j : y=b := Option.some.inj q
  rw [j]
  exact high P ne x b z

theorem successor (P : Word) (l : u.length%2^(h+2)=2^h) :
    iterateSource CTS.next (cfg P false u) (clock P u (h+2))=
      cfg P false (Select P u h) := by
  rw [cfg,clock,Weave.Machine.reached,selected P u h l];rfl

theorem duration (P : Word) (l : u.length%2^(h+2)=2^h) :
    0<clock P u (h+2) := by
  have q := Nat.two_pow_pos h
  have h' := Nat.mod_le u.length (2^(h+2))
  rw [clock,Timing.clock_succ]
  apply Nat.add_pos_left
  rw [Weave.cost]
  dsimp only
  omega

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])

include ne in
theorem transition {w : List α} (g : Ready c w) (f : Frames a c w u) (e : s≠hit) :
    ∃k,0<k ∧
      (if kind c w=.halt then watch s (cfg (a.program c) false u) k=hit
       else watch s (cfg (a.program c) false u) k=armed ∧
        ∃v,Frames a c (Track.step c w) v ∧
        iterateSource CTS.next (cfg (a.program c) false u) k=cfg (a.program c) false v) := by
  obtain ⟨h,l,t,n⟩ := command a c ne g f
  have r := visit (Switch.Command.present a c) e l t
  refine ⟨_,duration (a.program c) l,?_⟩
  split
  next k =>
    rw [r,entry,k];rfl
  next k =>
    rw [if_neg k] at n
    rw [r,if_pos ((entry_live c w).mpr k)]
    exact ⟨rfl,_,n,successor _ l⟩

end Rule30.TrackSpool.Herald
