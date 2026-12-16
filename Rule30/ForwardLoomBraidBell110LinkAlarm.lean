import Rule30.ForwardLoomBraidBell110LinkCrossing

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

variable {x y : Row} {s : Phase} {b p d : Bool} {t : Nat}

def Heard (x : Row) (d : Bool) := ∀u : Nat,u≤8168 →
    run x (1005+u) sensor=Holly.Home.beat (kind d) u

theorem Prime.early (h : Prime x s y) (e : Ends y) (v : Heard x d)
    (l : t<9162) : mark x t ↔ t=1321 ∧ d=false := by
  by_cases a : t<1005
  · have no : ¬mark x t := by
      intro r
      apply clear t (by omega)
      intro i
      have g : track.testBit (t+i.val)=run x (t+i.val) sensor := by
        by_cases c : t+i.val<1005
        · have z := (h.preCheck e).2 _ c
          rw [view_run,view] at z
          exact z
        have z := (ends ⟨t+i.val-1005,by omega⟩ d).1
        change track.testBit (1005+(t+i.val-1005))=Holly.Home.beat (kind d) (t+i.val-1005) at z
        rw [←v _ (by omega),Nat.add_sub_of_le (by omega)] at z
        exact z
      exact g.trans (r i)
    simp [no,show t≠1321 by omega]
  have u := starts d (fun _ => false)
  have q : mark x t ↔ mark (Bell110Dock.board d (fun _ => false)) t := by
    apply forall_congr'
    intro i
    change run x (t+i.val) sensor=_ ↔ run _ (t+i.val) _=_
    rw [show t+i.val=1005+(t+i.val-1005) by omega,v _ (by omega),u.hears _ (by omega)]
    rfl
  rw [q,Cert.vertical u,Nat.mod_eq_of_lt (by omega)]

theorem Station.quiet (h : Station x p) (u : t<period) : ¬mark x t := by
  unfold period at u
  by_cases b : t<9162
  · have a := Prime.early h (endsPanel _) (d:=true) h.hears b
    simp [a]
  intro q
  apply absent p t u
  intro i
  rw [h.finish (by omega) (by omega)]
  exact q i

theorem End.hears (h : End x b) (u : Nat) :
    run x (1005+u) sensor=Holly.Home.beat (kind (!b)) u := by
  have a := h.full.beat u
  rw [active,view_run,←run_add,view] at a
  have e : Holly.Home.beat (labelOf (result b)) u=Holly.Home.beat (kind (!b)) u := by
    cases b
    · rw [Holly.Home.beat,Holly.Home.beat,if_neg (fun g =>
        (by decide : labelOf (result false)≠0) g.1),if_neg (fun g =>
        (by decide : kind (!false)≠0) g.1)]
    rfl
  exact a.trans e

theorem End.vertical (h : End x b) (t : Nat) : mark x t ↔ t=1321 ∧ b=true := by
  by_cases l : t<9162
  · rw [Prime.early h standard (d:=!b) (fun i _ => h.hears i) l]
    cases b <;> simp
  have a : ¬mark x t := by
    intro q
    apply Cert.transit ⟨(t-1005)%101,by omega⟩
    intro i
    have z := h.hears (t-1005+i.val)
    have e : Holly.Home.beat (kind (!b)) (t-1005+i.val)=Cert.regular (t-1005+i.val) := by
      rw [Cert.regular,Holly.Home.beat,Holly.Home.beat,if_neg (fun g => by omega),
        if_neg (fun g => by omega)]
    rw [e,show 1005+(t-1005+i.val)=t+i.val by omega] at z
    exact (Cert.period101 (t-1005) i.val).symm.trans (z.symm.trans (q i))
  simp [a,show t≠1321 by omega]

theorem End.shows (h : End x true) : alarm x 1321 := by
  have a : Holly.Home.Trigger (active x) 0 := h.full
  have r0 := a.raw.after 316 (m:=363) (by decide)
  rw [alarm,Cert.fires]
  intro i l
  have r := r0 (344+i) (by omega)
  rw [show (-732:Int)+↑(316:Nat)+↑(344+i:Nat)= -72+↑i by omega,active,view_run,
    ←run_add,view,show (-818:Int)+(-72+↑i)= -890+↑i by omega] at r
  exact (Cert.seen ⟨i,l⟩).symm.trans r

structure Coupled (x : Row) (b : Bool) : Prop where
  first : Station x false
  second : Station (run x period) true
  output : End (run x 20158) b

theorem paired (h : Station x false) (q : read (face x)=false)
    (z : read (face (run x period))=b) : Coupled x b := by
  have a := h.again q
  have u := a.release
  rw [←run_add,z] at u
  exact ⟨h,a,u⟩

theorem Coupled.vertical (h : Coupled x b) (t : Nat) :
    mark x t ↔ t=21479 ∧ b=true := by
  by_cases l : t<20158
  · have a : ¬mark x t := by
      by_cases u : t<period
      · exact h.first.quiet u
      have q := h.second.quiet (t:=t-period) (by unfold period at *;omega)
      rw [←East.split,Nat.add_sub_of_le (by omega)] at q
      exact q
    simp [a,show t≠21479 by omega]
  have u := h.output.vertical (t-20158)
  rw [←East.split,Nat.add_sub_of_le (by omega)] at u
  rw [u,show t-20158=1321 ↔ t=21479 by omega]

theorem Coupled.spatial (h : Coupled x b) (t : Nat) :
    alarm x t ↔ t=21479 ∧ b=true := by
  constructor
  · exact fun a => (h.vertical t).mp (Cert.implies a)
  rintro ⟨rfl,rfl⟩
  have e := h.output.shows
  rw [alarm,←run_add] at e
  exact e

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
