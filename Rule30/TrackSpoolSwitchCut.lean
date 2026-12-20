import Rule30.TrackSpoolSwitchRun

/-! A one-cell diagnostic, distinct from the ordinary observation
theorem. The single high of a generated zero Y record lies on the
right-going ray of its outgoing parity. Flipping that cell flips
the outgoing parity at the next observation. On the last selected
letter this flips the complete next cursor. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1600000

def edit (x : Row) (s : Nat) (i : Int) :=
  Window.setAt (run x s) (i+↑s) (!Cross.raw x s i)
def earlier (P : Word) (h t : Nat) := stamp P h t (2*h+5)
def later (P : Word) (h t : Nat) := stamp P h t (2*h+6)
def change (P : Word) (x : Row) (z : Int) (h t j : Nat) :=
  run (edit x (earlier P h t+1) (ray z (radius P) j))
    (later P h t-(earlier P h t+1))

variable {P w : Word} {x : Row} {h t i s v : Nat}

theorem singleton (P : Word) (p : Bool) :
    text P p true (Track.emit P false)=[false,false,true,false,false,false,
      false,false,false,false,false,false] := by cases p <;> rfl

theorem order (P : Word) (h t : Nat) :
    date P h t (2*h+5)=earlier P h t+1 ∧ date P h t (2*h+6)=later P h t ∧
      earlier P h t+1<later P h t := by
  refine ⟨by rw [date,if_pos (by omega)];rfl,by rw [date,if_neg (by omega)];rfl,?_⟩
  let n := exponent P h t (2*h+5)
  have u : exponent P h t (2*h+6)=n+1 := by unfold n exponent;omega
  rw [earlier,later,stamp,stamp,u]
  change Cross.time n+1<Cross.time (n+1)
  unfold Cross.time
  have := Nat.two_pow_pos n
  rw [Nat.pow_succ];omega

theorem written (P : Word) (z : Int) (w : Word) (a : i<count t) (h : Nat) :
    wire P (run (board z (radius P) h t w) (earlier P h t+1))
        (earlier P h t) z (i+1) false 2 true=(!input w (pick h i)) := by
  have f : (laneBits h t w)[i+1]?=some (input w (pick h i)) := by
    rw [laneBits,List.getElem?_cons_succ,data,List.getElem?_append_left
      (by rw [select,List.length_ofFn];exact a),select,List.getElem?_ofFn,dif_pos a]
  exact lowPin (live (e:=exponent P h t (2*h+5)) z w (by unfold exponent;omega)) f

theorem altered (x : Row) (i : Int) (a : s≤v) :
    run (edit x s i) (v-s) (i+↑v)=(!Cross.raw x v i) := by
  have g (j : Int) (l : i+s<j) (u : j≤i+s+2*↑(v-s:Nat)) :
      edit x s i j=run x s j := by rw [edit,Window.setAt,if_neg (by omega)]
  have h := Lanes.leading g (v-s) (Int.le_refl _)
  rw [show i+↑s+↑(v-s:Nat)=i+↑v by omega,←run_add,show s+(v-s)=v by omega,
    show edit x s i (i+↑s)=(!Cross.raw x s i) by rw [edit,Window.setAt,if_pos rfl]] at h
  unfold Cross.raw at *
  cases e : run x s (i+s) <;> rw [e] at h <;>
    cases f : run x v (i+v) <;> rw [f] at h <;> simpa using h

theorem switched (P : Word) (x : Row) (z : Int) (h t j : Nat) :
    change P x z h t j (ray z (radius P) j+↑(later P h t))=
      (!Cross.raw x (later P h t) (ray z (radius P) j)) :=
  altered x _ (Nat.le_of_lt (order P h t).2.2)

theorem terminal (P w : Word) (z : Int) (h t : Nat) :
    let x := board z (radius P) h t w
    cursor (change P x z h t (count t)) (later P h t) z (radius P) t=
      (!finish (phase t) (select h t w)) := by
  let x := board z (radius P) h t w
  have g : Cross.Live x (later P h t) z true (radius P) (laneBits h t w) :=
    live _ _ (by unfold exponent;omega)
  rw [←endAt g]
  exact switched P x z h t (count t)

theorem last (P w : Word) (z : Int) (h : Nat) (l : 0<count t) :
    let x := board z (radius P) h t w
    let s := earlier P h t
    wire P (run x (s+1)) s z (count t) false 2 true=(!input w (pick h (count t-1))) ∧
    (reused P (change P x z h t (count t)) (later P h t) z t false).phase=
      Weave.slot (!finish (phase t) (select h t w)) := by
  have f := written P z w (show count t-1<count t by omega) h
  rw [Nat.sub_add_cancel l] at f
  exact ⟨f,congrArg Weave.slot (terminal P w z h t)⟩

end Rule30.TrackSpool.Switch
