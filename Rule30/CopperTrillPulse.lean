import Rule30.CopperTrillEmitter

/-! A genuine pulse in every positive forty-command block. The width distinguishes the three possible slots and determines one fixed start time for the stationary detector. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

def atTime (x : Row) (t i : Nat) := MovingReel.watch x (t+period*i)
def packet (x : Row) (t d : Nat) :=
  ¬atTime x t 0 ∧ atTime x t 1 ∧ atTime x t 2 ∧ atTime x t 3 ∧ atTime x t 4 ∧
    atTime x t (4+d) ∧ ¬atTime x t (5+d)

def report (x : Row) (t : Nat) := ∃d : Nat,d<3 ∧ packet x (t+period*(10*d)) d

def offset (n : Nat) := moment (n+3)
def cycle := 530800

variable (u : Pins) (n : Nat) (e : Row)

theorem masks (r i d : Nat) (l : i<9) (s : r≤2) (v : d<3) :
    (¬signal u r i=true) ∧ signal u r (i+1)=true ∧ signal u r (i+2)=true ∧
      signal u r (i+3)=true ∧ signal u r (i+4)=true ∧ signal u r (i+(4+d))=true ∧
      ¬signal u r (i+(5+d))=true ↔ i=2 ∧ even u=true ∧ d=r := by
  have z : ∀a b c : Bool,∀p : Fin 3,∀j : Fin 9,∀q : Fin 3,
      let v := Pins.mk a b c
      let f := signal v p.val
      let i := j.val
      let d := q.val
      (¬f i=true) ∧ f (i+1)=true ∧ f (i+2)=true ∧ f (i+3)=true ∧ f (i+4)=true ∧
        f (i+(4+d))=true ∧ ¬f (i+(5+d))=true ↔ i=2 ∧ even v=true ∧ d=p.val := by decide
  exact z u.a u.b u.c ⟨r,by omega⟩ ⟨i,l⟩ ⟨d,v⟩

theorem burst (k i d : Nat) (h : i<9) (v : d<3) :
    packet (board u n e) (moment (start n k+i)) d ↔ i=2 ∧ even u=true ∧ d=stage k := by
  have g (j : Nat) (l : j≤7) :
      atTime (board u n e) (moment (start n k+i)) j ↔ signal u (stage k) (i+j)=true := by
    rw [atTime,show moment (start n k+i)+period*j=moment (start n k+(i+j)) by
      unfold moment period;omega,localAt _ _ _ _ _ (by omega)]
  rw [packet,g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega),
    g _ (by omega),g _ (by omega),g _ (by omega),Nat.add_zero,masks _ _ _ _ h (stageBound _) v]

theorem sent (t d : Nat) (v : d<3) : packet (board u n e) t d ↔
    even u=true ∧ ∃k,t=moment (start n k+2) ∧ d=stage k := by
  constructor
  · intro h
    obtain ⟨k,i,a,b⟩ := (lamp u n e (t+period*1)).mp h.2.1
    have l := short _ b
    by_cases y : i=0
    · subst i
      have c := h.2.2.2.1
      have f := h.2.2.2.2.1
      rw [atTime,show t+period*3=moment (start n k+2) by unfold moment period at *;omega,
        localAt _ _ _ _ _ (by decide)] at c
      rw [atTime,show t+period*4=moment (start n k+3) by unfold moment period at *;omega,
        localAt _ _ _ _ _ (by decide)] at f
      have g : (!even u)=true := (Bool.and_eq_true _ _ |>.mp c).2
      have r : even u=true := (Bool.and_eq_true _ _ |>.mp f).2
      simp [r] at g
    have z : t=moment (start n k+(i-1)) := by unfold moment period at *;omega
    rw [z,burst _ _ _ _ _ _ (by omega) v] at h
    rw [z,h.1]
    exact ⟨h.2.1,k,rfl,h.2.2⟩
  rintro ⟨v',k,rfl,r⟩
  exact (burst _ _ _ _ _ _ (by decide) v).mpr ⟨rfl,v',r⟩

theorem timing (t : Nat) : report (board u n e) t ↔
    even u=true ∧ ∃i,t=offset n+cycle*i := by
  constructor
  · rintro ⟨d,v,p⟩
    obtain ⟨a,k,w,rfl⟩ := (sent u n e _ _ v).mp p
    exact ⟨a,k,by unfold start moment period at w;unfold offset cycle moment period;omega⟩
  rintro ⟨z,k,rfl⟩
  have v : stage k<3 := Nat.lt_succ_of_le (stageBound k)
  refine ⟨_,v,(sent _ _ _ _ _ v).mpr ⟨z,k,?_,rfl⟩⟩
  unfold start offset cycle moment period;omega

end Rule30.Copper.Trill
