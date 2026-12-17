import Rule30.PentaTollEastStrikeGridFifoCadenceSecond
import Rule30.Cascade

/-! A nonconstant periodic eastern tail of period one modulo three
never becomes constant. Every constant image under Rule 30 would
force a three-periodic predecessor. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Ring
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1450

def row (x : Row) (t i : Nat) := Ruler.frame x t i
def spaced (x : Row) (a q : Nat) := ∀i : Nat,a≤i → x (↑(i+q:Nat))=x i
def varied (x : Row) (a : Nat) := ¬∀i : Nat,a≤i → x (↑(i+1:Nat))=x i

theorem update (x : Row) (t i : Nat) :
    row x (t+1) i=localRule (row x t i) (row x t (i+1)) (row x t (i+2)) := by
  unfold row Ruler.frame
  rw [run,Rule30.step,show (i:Int)+↑(t+1:Nat)-1=↑i+↑t by omega,
    show (i:Int)+↑(t+1:Nat)+1=↑(i+2:Nat)+↑t by omega,
    show (i:Int)+↑(t+1:Nat)=↑(i+1:Nat)+↑t by omega]

theorem returned {x : Row} {a q : Nat} (h : spaced x a q) (t : Nat) : spaced (Ruler.frame x t) a q := by
  induction t with
  | zero => rwa [Ruler.origin]
  | succ t ih =>
    intro i l
    change row x (t+1) (i+q)=row x (t+1) i
    rw [update,update,show i+q+1=i+1+q by omega,show i+q+2=i+2+q by omega]
    unfold row
    rw [ih _ l,ih _ (by omega),ih _ (by omega)]

theorem inverse (a b c d e f : Bool)
    (p : localRule b c d=localRule a b c)
    (q : localRule c d e=localRule b c d)
    (r : localRule d e f=localRule c d e) : d=a := by decide +revert +kernel

theorem active {x : Row} {a q : Nat} (h : spaced x a q) (l : q%3=1) (g : varied x a)
    (t : Nat) : varied (Ruler.frame x t) a := by
  induction t with
  | zero => rwa [Ruler.origin]
  | succ t ih =>
    intro k
    have p (i : Nat) (b : a≤i) :
        localRule (row x t (i+1)) (row x t (i+2)) (row x t (i+3))=
          localRule (row x t i) (row x t (i+1)) (row x t (i+2)) := by
      rw [←update,←update]
      exact k i b
    have v (i : Nat) (b : a≤i) : row x t (i+3)=row x t i :=
      inverse _ _ _ _ _ _ (p i b) (p (i+1) (by omega)) (p (i+2) (by omega))
    have u (i m : Nat) (b : a≤i) : row x t (i+3*m)=row x t i := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,v _ (by omega),ih]
    apply ih
    intro i b
    change row x t (i+1)=row x t i
    rw [←u (i+1) (q/3) (by omega),show i+1+3*(q/3)=i+q by omega]
    exact returned h t _ b

theorem bright {x : Row} {a q : Nat} (h : spaced x a q) (l : q%3=1) (g : varied x a)
    (t n : Nat) : ∃i : Nat,a≤i ∧ n≤i ∧ row x t i=true := by
  apply Classical.byContradiction
  intro no
  have dark (i : Nat) (b : a≤i) : row x t i=false := by
    have v (m : Nat) : row x t (i+q*m)=row x t i := by
      induction m with
      | zero => rw [Nat.mul_zero,Nat.add_zero]
      | succ m ih =>
        rw [Nat.mul_succ,←Nat.add_assoc]
        exact (returned h t _ (by omega)).trans ih
    rw [←v n]
    apply Bool.eq_false_iff.mpr
    have := Nat.le_mul_of_pos_left n (show 0<q by omega)
    exact fun y => no ⟨_,by omega,by omega,y⟩
  exact active h l g t (fun i b => (dark (i+1) (by omega)).trans (dark i b).symm)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Ring
