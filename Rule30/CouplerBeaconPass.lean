import Rule30.CouplerBeaconSlot

/-! A single generated register on every synchronized controller
command. The same position on the last binary sweep announces all
kinds, even when the stride changes between commands. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def cell := 2*slot a+1

def bit (w : List α) := decide (kind c w≠.halt)

theorem fromTape (P u : Word) (h : Nat) (l : u.length%2^(h+2)=2^h) :
    ∃ v, (machine P).state (false,u) (h+1)=(true,v) ∧
      ∀ i,v[2*i+1]?=(pick (2^(h+2)) (2^(h+1)) u)[i]? := by
  have e : u.length=2^h*(4*(u.length/2^(h+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨v,g,_,m⟩ := half_selection P u h _ e
  refine ⟨v,g,fun i => ?_⟩
  rw [m,pick_at_of_pos (Nat.two_pow_pos _),show 2*(2*i+1)=4*i+2 by omega,
    Nat.mul_add,Nat.pow_succ 2 h,(quarters h).1,Nat.mul_assoc]

variable {w : List α} {u : Word}

def Outcome (w : List α) (u : Word) :=
  if kind c w=.halt then ∃n,u=Z n else a.Represents c (Track.step c w) u

structure Pass (w : List α) (u : Word) (h : Nat) (v : Word) : Prop where
  height : u.length%2^(h+2)=2^h
  register : (machine (a.program c)).state (false,u) (h+1)=(true,v)
  reads : v[cell a]?=some (bit c w)
  finish : (machine (a.program c)).state (false,u) (h+2)=
    (false,Select (a.program c) u h)
  output : Outcome a c w (Select (a.program c) u h)

theorem command (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : Ready c w) (r : a.Represents c w u) : ∃h v,Pass a c w u h v := by
  obtain ⟨s,p,rfl⟩ := r
  obtain ⟨t,f,g⟩ := trace c (a.extra c) ne hw p
  obtain ⟨h,m,z⟩ := entry_case a c w
  have d := a.end_offset c f
  rw [m,z] at d
  have y := finish_mod d
  obtain ⟨v,j,l⟩ := fromTape (a.program c) _ _ y
  refine ⟨h,v,y,j,?_,selected _ _ _ y,?_⟩
  · rw [cell,l,←m,←z]
    have q : live (entry c w)=bit c w := by rw [Bool.eq_iff_iff,entry_live,bit,decide_eq_true_iff]
    rw [←q]
    exact signal a c f
  have b : Select (a.program c) (a.raw c s) h =
      (a.scan c (entry c w) s).flatMap (emit (a.program c)) := by
    rw [Select,Alphabet.scan,m,z]
  rw [Outcome,b]
  by_cases e : kind c w=.halt
  · have k : live (entry c w)=false := by rw [entry,e];rfl
    obtain ⟨n,x⟩ := a.scan_stop c f k
    rw [if_pos e,x,Alphabet.zero_emit]
    exact ⟨n,rfl⟩
  rw [if_neg e,a.scan_live c f ((entry_live c w).mpr e),a.restore]
  exact ⟨_,g e,rfl⟩

end Rule30.Coupler.Beacon
