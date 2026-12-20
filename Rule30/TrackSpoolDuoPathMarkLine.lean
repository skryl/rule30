import Rule30.TrackSpoolDuoPathMarkScreen

/-! Locate a surviving marker by slot number. Propagate an edit
at this site through any number of other slots. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Quad (Q code Live)
open Quad.Cut (Changed)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {α : Type} (a : Alphabet α) (r : Nat) (u : Sym α → Action)
    (q : Q) (l : List (Sym α)) (t : Sym α) (v : List (Sym α))
    {j : Nat} {x : Row} {z : Int}

def index (k : Nat) := width a r*k+offset a r

def kept := bit (scan u q l) (u t)

theorem shortIndex :
    index a r l.length < (strip a r u (l++t::v)).length := by
  have k := Nat.mul_le_mul_left (width a r)
    (show l.length+1≤(l++t::v).length by simp)
  rw [Nat.mul_succ] at k
  rw [total,index]
  have := short a r
  omega

theorem singleton (h : kept u q l t=true) :
    Changed true q (strip a r u (l++[t])) (index a r l.length) (scan u q (l++[t])) := by
  have k := Quad.Cut.prepended (carryOut a r u q l) (unitHit a r u _ _ h)
  rw [total] at k
  rw [strip,List.flatMap_append,List.flatMap_singleton,Strike.scanAppend]
  exact k

theorem passes (h : kept u q l t=true) :
    Changed true q (strip a r u (l++t::v)) (index a r l.length)
      (scan u q (l++t::v)) := by
  have g := unitHit a r u _ _ h
  have h₀ : offset a r<(unit a r u t).length := by rw [unitWidth];exact short _ _
  have k : Changed true (scan u q l) (unit a r u t++strip a r u v) (offset a r)
      (scan u (advance (u t) (scan u q l)) v) := by
    apply Quad.Cut.extended g h₀ (act ..)
    exact fun d e => ⟨_,Strike.through u v e,carryOut ..⟩
  have e := Quad.Cut.prepended (carryOut a r u q l) k
  rw [total] at e
  rw [strip,List.flatMap_append,List.flatMap_cons,Strike.scanAppend]
  exact e

theorem literal (d : Live x j z q (strip a r u (l++t::v))) :
    run x (j+1) (z-↑(index a r l.length)+↑(j+1:Nat))=kept u q l t := by
  have k := raw (Strike.atSlot a r u q l t v d)
  rw [Cross.raw,Duo.finish] at k
  rw [index,Int.natCast_add,←Int.sub_sub]
  exact k

theorem divide (y : Row) (s : Nat) (z : Int) (f : Table α) (k m : Nat) :
    display a r y s z f (k+m)=display a r y s z f k ++
      display a r y s (Duo.finish a r z k) f m := by
  induction k generalizing z with
  | zero => simp [display,Duo.finish]
  | succ k ih =>
    rw [Nat.succ_add,display,display,ih,List.append_assoc]
    have e : Duo.finish a r z (k+1)=Duo.finish a r (Duo.next a r z) k := by
      rw [Duo.finish,Duo.finish,Duo.next,Nat.mul_succ];omega
    rw [e]

end Rule30.TrackSpool.Duo.Twins.Path.Mark
