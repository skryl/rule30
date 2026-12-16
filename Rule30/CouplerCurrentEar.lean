import Rule30.CouplerCurrent

/-! One stationary column can distinguish the first missing high
of an incoming 010 from a mistimed change, without a supplied
phase, transit duration or separate clock column. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open QueueVeto.FuseLine (trailer clean repeatBit relay background)

def drift (x : Row) (s : Int) (t : Nat) := 11≤t ∧ run x t s≠run x (t-11) s

def Hear (x : Row) (s : Int) :=
  ∃t, drift x s t ∧ (∀u,u<t → ¬drift x s u) ∧
    run x (t-6) s=false ∧ run x (t-1) s=false ∧ pulse x s (t+2)

def normal (u : Nat) := bit (638+39*↑(u%11:Nat))

theorem normalStep (u : Nat) (h : 11≤u) : normal (u-11)=normal u := by
  rw [normal,normal,show (u-11)%11=u%11 by omega]

private theorem samples : ∀r : Fin 11,
    normal (r.val+11-6)=false → normal (r.val+11-1)=false → r.val=9 := by
  decide +kernel

theorem urgent (u : Nat) (h : 11≤u) (a : normal (u-6)=false)
    (b : normal (u-1)=false) : u%11=9 := by
  apply samples ⟨u%11,by omega⟩
  all_goals dsimp only;unfold normal at *;first
    | rw [show (u%11+11-6)%11=(u-6)%11 by omega];exact a
    | rw [show (u%11+11-1)%11=(u-1)%11 by omega];exact b

variable {x : Row} {s : Int} {m t : Nat}

theorem clear (g : live x s) (e : t+2<26*m) :
    run x t (s-13*↑m)=normal (t+7*m) := by
  by_cases h : t+5<26*m
  · rw [clean g h,background];rfl
  have u := repeatBit (n:=m) g (by omega) ⟨t+5-26*m,by omega⟩
  dsimp only at u
  rw [show 26*m-5+(t+5-26*m)=t by omega] at u
  rw [u,normal]
  rcases (show t+5=26*m ∨ t+4=26*m ∨ t+3=26*m by omega) with v|v|v
  · rw [show t+5-26*m=0 by omega,show (t+7*m)%11=6 by omega];decide
  · rw [show t+5-26*m=1 by omega,show (t+7*m)%11=7 by omega];decide
  rw [show t+5-26*m=2 by omega,show (t+7*m)%11=8 by omega];decide

theorem matchEar {a : Nat} (e : a+13≤t+2) (p : pulse x s (t+2))
    (q : ∀u,u<t → run x u s=normal (u+7*m)) (k : t+2=26*m) :
    Hear (run x a) s := by
  have v : run x t s=false := by simpa using p.2.1
  refine ⟨t-a,⟨by omega,?_⟩,?_,?_,?_,?_⟩
  · rw [←run_add,←run_add,Nat.add_sub_of_le (by omega),
      show a+(t-a-11)=t-11 by omega,v,q _ (by omega),normal,
      show (t-11+7*m)%11=9 by omega]
    decide
  · rintro u l ⟨h,d⟩
    apply d
    rw [←run_add,←run_add,q _ (by omega),q _ (by omega),normal,normal,
      show (a+(u-11)+7*m)%11=(a+u+7*m)%11 by omega]
  · rw [←run_add,q _ (by omega),normal,show (a+(t-a-6)+7*m)%11=3 by omega];decide
  · rw [←run_add,q _ (by omega),normal,show (a+(t-a-1)+7*m)%11=8 by omega];decide
  rw [pulse,←run_add,←run_add,←run_add,show a+(t-a+2-2)=t+2-2 by omega,
    show a+(t-a+2-1)=t+2-1 by omega,show a+(t-a+2)=t+2 by omega]
  exact ⟨by omega,p.2⟩

theorem muteEar {a : Nat} (e : a+11≤t) (v : run x t s≠normal (t+7*m))
    (q : ∀u,u<t → run x u s=normal (u+7*m)) (k : (t+7*m)%11≠9) :
    ¬Hear (run x a) s := by
  rintro ⟨u,⟨h,w⟩,l,b,c,_⟩
  rcases Nat.lt_trichotomy (a+u) t with z|z|z
  · apply w
    rw [←run_add,←run_add,q _ z,q _ (by omega),normal,normal,
      show (a+(u-11)+7*m)%11=(a+u+7*m)%11 by omega]
  · apply k
    rw [←run_add,q _ (by omega),show a+(u-6)+7*m=t+7*m-6 by omega] at b
    rw [←run_add,q _ (by omega),show a+(u-1)+7*m=t+7*m-1 by omega] at c
    exact urgent _ (by omega) b c
  apply l (t-a) (by omega)
  refine ⟨by omega,?_⟩
  rw [←run_add,←run_add,Nat.add_sub_of_le (by omega),q (a+(t-a-11)) (by omega),normal,
    show (a+(t-a-11)+7*m)%11=(t+7*m)%11 by omega]
  exact v

end Rule30.Coupler.Current
