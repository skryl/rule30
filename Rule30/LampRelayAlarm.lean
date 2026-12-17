import Rule30.LampRelayRun

/-!
One test of sites −17 through 12 works for every program and distance.
Translation is fixed once the program and desired answer are specified.
The observer uses no time index and no memory. Every hit certifies a
real overwrite whose new value controls the next command.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (positive)
open LampRenew (changes Overwrite)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def alarm (u : Row) : Prop :=
  (∀ i : Int, -17≤i → i≤0 → u i=wall 0 (-i).toNat) ∧ LampRenew.alarm u

theorem localAlarm (u v : Row) (h : ∀ i : Int, -17≤i → i≤12 → u i=v i) :
    alarm u ↔ alarm v := by
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => by
      rw [h i a (by omega)]
  apply LampRenew.localAlarm
  intro i e
  simp only [LampRenew.sites,List.mem_cons,List.not_mem_nil,or_false] at e
  exact h i (by omega) (by omega)

theorem guarded {p : Bool} {u : Row} (h : alarm (view p u)) : guard p u := by
  intro i l m
  have r := limits p
  have e := h.1 (i-↑(station p)) (by omega) (by omega)
  rw [view,show ↑(station p)+(i-↑(station p))=i by omega,
    show -(i-↑(station p))=↑(station p)-i by omega] at e
  exact e

theorem starts {x : Nat} (h : Ready x) : alarm (row x) ↔ changes x=true := by
  rw [alarm,LampRenew.starts h]
  exact and_iff_right (fun _ _ l => left _ _ l)

def input (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  view (positive g) (initial n g a b u)

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem selected (q : Bool) (t : Nat) :
    alarm (view q (run (initial n g a b u) t)) ↔ q=choice g a b ∧
      ∃ i, t=launch n+8*i ∧ changes (word (memory n g a b u) i)=true := by
  have h := ready n g a b u
  constructor
  · intro e
    have k := guarded e
    have l : launch n≤t := Nat.le_of_not_gt fun f => quiet n g a b u t f q k
    let d := t-launch n
    have z : t=launch n+d := by unfold d;omega
    rw [z,run_add] at k
    have s := unique (by simpa using active n g a b u 0) h d k
    rw [s,z,active] at e
    obtain ⟨i,f,w⟩ := (LampRenew.reports h d).mp e.2
    exact ⟨s,i,by omega,w⟩
  rintro ⟨rfl,i,rfl,d⟩
  rw [active,h.round,starts (h.stable i)]
  exact d

theorem agrees : positive g=choice g a b ↔ Program.value g a b=true := by
  rw [←Seven.Jump.valid]
  unfold choice
  cases positive g <;> cases Seven.Jump.pulse (Seven.Jump.select g) a b <;> decide

theorem reports (t : Nat) :
    alarm (run (input n g a b u) t) ↔ Program.value g a b=true ∧
      ∃ i, t=launch n+8*i ∧ changes (word (memory n g a b u) i)=true := by
  rw [input,←shift,selected,agrees]

theorem sound {t : Nat} (e : alarm (run (input n g a b u) t)) :
    Overwrite (run (input n g a b u) t) := by
  obtain ⟨y,i,rfl,d⟩ := (reports n g a b u t).mp e
  have h := ready n g a b u
  rw [input,←shift,(agrees g a b).mpr y,active,h.round]
  exact LampRenew.overwrite (h.stable i) d

theorem window (t : Nat) :
    Program.value g a b=true ↔ ∃ r, t≤r ∧ r<max t (launch n)+1216 ∧
      alarm (run (input n g a b u) r) ∧ Overwrite (run (input n g a b u) r) := by
  constructor
  · intro y
    obtain ⟨i,l,k,c⟩ := LampRenew.recurring (ready n g a b u) ((t-launch n+7)/8)
    have e := (reports n g a b u (launch n+8*i)).mpr ⟨y,i,rfl,c⟩
    exact ⟨_,by omega,by omega,e,sound n g a b u e⟩
  rintro ⟨r,_,_,e,_⟩
  exact ((reports n g a b u r).mp e).1

theorem eventually (t : Nat) :
    (∃ r, t≤r ∧ alarm (run (input n g a b u) r)) ↔ Program.value g a b=true := by
  constructor
  · rintro ⟨r,_,e⟩
    exact ((reports n g a b u r).mp e).1
  intro y
  obtain ⟨r,l,_,e,_⟩ := (window n g a b u t).mp y
  exact ⟨r,l,e⟩

end Rule30.Quick.LampRelay
