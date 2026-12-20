import Rule30.TrackSpoolAlarm

/-! An optional physical end mark makes the initial width recoverable
on *each* observed row. It has its own fixed-period encoding. The
unmarked alarm theorem is not claimed after adding this mark. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open Window
set_option Elab.async false

def guardAt (z : Int) (n : Nat) := z+pitch*n+1201
def tagged (z : Int) (bs : Word) (i : Int) :=
  if i=guardAt z bs.length then true else place z bs i
def size (n : Nat) := 6000*(n+1)
def data (f : Nat → Nat) (bs : Word) :=
  List.ofFn fun i : Fin (f bs.length) => tagged 252 bs i.val
def board (f : Nat → Nat) : Encoding := ⟨left,right,fun _ => 0,data f⟩
def fenced := board size

theorem assemble (f : Nat → Nat) (bs : Word) (hf : f bs.length=6000*(bs.length+1)) :
    (board f).row bs=tagged 252 bs := by
  funext i
  simp only [Encoding.row,board,data,List.length_ofFn]
  split
  · rename_i l
    rw [leftBit,tagged,if_neg (by unfold guardAt pitch;omega),
      west _ _ _ (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [rightBit,tagged,if_neg (by unfold guardAt pitch;omega),
    east _ _ _ (by unfold pitch;omega),Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem build (bs : Word) : fenced.row bs=tagged 252 bs := assemble size bs rfl

theorem readyTag (z : Int) (bs : Word) : Ready (tagged z bs) z bs := by
  intro n b a i l r
  have h : n<bs.length := List.getElem?_eq_some_iff.mp a |>.choose
  rw [tagged,if_neg (by unfold guardAt pitch at *;omega)]
  exact ready z bs n b a i l r

theorem guardStock (z : Int) (bs : Word) (n : Nat) (l : n≤bs.length) (i : Int)
    (a : guardAt z n≤i) (b : i≤guardAt z n+1500) : place z bs i=Pulse.base z i := by
  by_cases e : n=bs.length
  · subst n
    exact east _ _ _ (by unfold guardAt at *;omega)
  have m : n<bs.length := by omega
  have g := ready z bs n bs[n] (List.getElem?_eq_getElem m)
  rw [g i (by unfold guardAt at *;omega) (by unfold guardAt at *;omega),
    exterior _ _ _ (Or.inr (by unfold guardAt at *;omega)),Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold pitch
  omega

theorem inside {x y : Row} {a b : Int} (h : ∀ i,a<i → i≤b → x i=y i)
    (t : Nat) (i : Int) (l : a+↑t<i) (r : i+t≤b) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

theorem leading {x y : Row} {a b : Int} (h : ∀ i,a<i → i≤b → x i=y i)
    (t : Nat) (l : a+2*t≤b) : (run x t (a+t) ^^ run y t (a+t))=(x a ^^ y a) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,run,step,step,show a+↑(t+1:Nat)-1=a+↑t by omega,
      inside h t (a+↑(t+1:Nat)) (by omega) (by omega),
      inside h t (a+↑(t+1:Nat)+1) (by omega) (by omega),←ih (by omega)]
    simp only [localRule]
    generalize run x t (a+t)=u
    generalize run y t (a+t)=v
    generalize run y t (a+↑(t+1:Nat))=s
    generalize run y t (a+↑(t+1:Nat)+1)=r
    cases u <;> cases v <;> cases s <;> cases r <;> rfl

def date (t : Nat) := t≤750 ∧ (t%5=0 ∨ t%5=2)
def flag (x : Row) (z : Int) (t n : Nat) := x (guardAt z n+t)
def Count (x : Row) (z : Int) (t n : Nat) :=
  flag x z t n=true ∧ ∀ i<n,flag x z t i=false

theorem seen (z : Int) (bs : Word) (n t : Nat) (l : n≤bs.length) (d : date t) :
    flag (run (tagged z bs) t) z t n=decide (n=bs.length) := by
  unfold date at d
  have h (i : Int) (a : guardAt z n<i) (b : i≤guardAt z n+1500) :
      tagged z bs i=Pulse.base z i := by
    rw [tagged,if_neg (by unfold guardAt pitch at *;omega),guardStock _ _ _ l _ (by omega) b]
  have e := leading h t (by omega)
  have q : run (Pulse.base z) t (guardAt z n+t)=false := by
    rw [Pulse.travel,Pulse.base,decide_eq_false]
    unfold guardAt pitch
    omega
  rw [q,Bool.xor_false,tagged,guardStock _ _ _ l _ (by omega) (by omega),
    show Pulse.base z (guardAt z n)=false by
      rw [Pulse.base,decide_eq_false];unfold guardAt pitch;omega,
    Bool.xor_false] at e
  rw [flag,e]
  by_cases p : n=bs.length
  · rw [p,if_pos rfl,decide_eq_true rfl]
  rw [if_neg (by unfold guardAt pitch;omega),decide_eq_false p]

theorem count (z : Int) (bs : Word) (t : Nat) (d : date t) :
    Count (run (tagged z bs) t) z t bs.length := by
  constructor
  · rw [seen _ _ _ _ (Nat.le_refl _) d,decide_eq_true rfl]
  intro i l
  rw [seen _ _ _ _ (by omega) d,decide_eq_false (by omega)]

theorem unique {x : Row} {z : Int} {t n m : Nat}
    (p : Count x z t n) (q : Count x z t m) : n=m := by
  rcases Nat.lt_trichotomy n m with l|l|l
  · exact False.elim (by have c := q.2 _ l;rw [p.1] at c;contradiction)
  · exact l
  exact False.elim (by have c := p.2 _ l;rw [q.1] at c;contradiction)

end Rule30.TrackSpool.Lanes
