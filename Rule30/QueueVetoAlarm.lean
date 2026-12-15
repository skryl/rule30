import Rule30.QueueVetoContact

/-!
Two fixed vertical words. Test them every tick, without knowing the
arrival time. During any period of silence the intact background
excludes both words, including across all clock wraps.
-/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def two (x : Row) (b : Int) (u : Nat) :=
  1≤u ∧ run x (u-1) (b-7)=false ∧ run x u (b-7)=false

def three (x : Row) (b : Int) (u : Nat) :=
  2≤u ∧ run x (u-2) b=false ∧ run x (u-1) b=false ∧ run x u b=false

def Onset (f : Nat → Prop) (u : Nat) := f u ∧ ∀ v<u, ¬f v

def Intact (x : Row) (b : Int) (a t : Nat) :=
  ∀ i≤t, Lower (run x i) b (a+i)

theorem intact (h : Lower x b a) (g : ∀ i<t, ¬hit (run x i) b) : Intact x b a t := by
  intro i l
  induction i with
  | zero => exact h
  | succ i ih => exact (ih (by omega)).next (g i l)

private theorem noTwo (k : Nat) :
    ¬(ground k 7=false ∧ ground (k+1) 7=false) := by
  have table : ∀ i : Fin 13,
      ¬(ground i.val 7=false ∧ ground (i.val+1) 7=false) := by decide +kernel
  have e := table ⟨k%13,by omega⟩
  simpa only [ground,field,Nat.mod_mod,show (k%13+1)%13=(k+1)%13 by omega] using e

private theorem noThree (k : Nat) :
    ¬(clock k=false ∧ clock (k+1)=false ∧ clock (k+2)=false) := by
  have table : ∀ i : Fin 13,
      ¬(clock i.val=false ∧ clock (i.val+1)=false ∧ clock (i.val+2)=false) := by decide
  have e := table ⟨k%13,by omega⟩
  simpa only [clock,Nat.mod_mod,show (k%13+1)%13=(k+1)%13 by omega,
    show (k%13+2)%13=(k+2)%13 by omega] using e

theorem silent (g : Intact x b a t) : ¬two x b t ∧ ¬three x b t := by
  constructor
  · rintro ⟨l,f,k⟩
    have u := g (t-1) (by omega) 7
    have v := g t (by omega) 7
    rw [show a+t=a+(t-1)+1 by omega] at v
    exact noTwo _ ⟨u.symm.trans f,v.symm.trans k⟩
  rintro ⟨l,i,j,k⟩
  have h := (g (t-1) (by omega)).current
  have u := (g t (by omega)).current
  rw [show a+(t-1)=a+(t-2)+1 by omega] at h
  rw [show a+t=a+(t-2)+2 by omega] at u
  exact noThree _ ⟨(g (t-2) (by omega)).current.symm.trans i,h.symm.trans j,u.symm.trans k⟩

theorem quiet (h : Lower x b a) (g : ∀ i, ¬hit (run x i) b) (u : Nat) :
    ¬two x b u ∧ ¬three x b u := silent (intact h (fun i _ => g i))

theorem pair (g : Intact x b a t) (d : run x t (b+1)=true) (s : (a+t)%13=11) :
    Onset (two x b) (t+14) := by
  have h : Lower (run x t) b 11 := (g t (by omega)).phase s
  have key (j : Nat) (l : j≤14) :
      run x (t+j) (b-7)=(0x15b6:Nat).testBit j := by
    rw [run_add];exact readings h d j l
  constructor
  · refine ⟨by omega,?_,?_⟩
    · rw [show t+14-1=t+13 by omega,key _ (by omega)];decide
    rw [key _ (by omega)];decide
  intro i li
  by_cases p : i≤t
  · exact (silent (a:=a) (fun j l => g j (by omega))).1
  obtain ⟨j,rfl⟩ : ∃ j, i=t+j+1 := ⟨i-t-1,by omega⟩
  rintro ⟨_,e,f⟩
  rw [Nat.add_sub_cancel,key _ (by omega)] at e
  rw [Nat.add_assoc,key _ (by omega)] at f
  have table : ∀ k : Fin 13, ¬((0x15b6:Nat).testBit k.val=false ∧
      (0x15b6:Nat).testBit (k.val+1)=false) := by decide
  exact table ⟨j,by omega⟩ ⟨e,f⟩

theorem triple (g : Intact x b a t) (d : run x t (b+1)=true) (s : (a+t)%13=11) :
    Onset (three x b) (max 2 (t+1)) := by
  have h : Lower (run x t) b 11 := (g t (by omega)).phase s
  have key (j : Nat) (l : j≤2) : run x (t+j) b=false := by
    rw [run_add];exact tip h d j l
  constructor
  · by_cases z : t=0
    · subst t
      exact ⟨by decide,key 0 (by decide),key 1 (by decide),key 2 (by decide)⟩
    rw [show max 2 (t+1)=t+1 by omega]
    refine ⟨by omega,?_,?_,key 1 (by decide)⟩
    · rw [(g _ (by omega)).current,clock,show (a+(t+1-2))%13=10 by omega]
      decide
    rw [Nat.add_sub_cancel]
    exact key 0 (by decide)
  intro i l
  by_cases p : i≤t
  · exact (silent (a:=a) (fun j u => g j (by omega))).2
  intro v
  have := v.1
  omega

theorem alarms (h : Lower x b a) (f : First x b t) (s : (a+t)%13=11) :
    Onset (two x b) (t+14) ∧ Onset (three x b) (max 2 (t+1)) :=
  ⟨pair (intact h f.2) f.1.2 s,triple (intact h f.2) f.1.2 s⟩

end Rule30.QueueVeto.Contact
