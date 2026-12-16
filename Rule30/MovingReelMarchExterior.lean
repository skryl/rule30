import Rule30.MovingReelMarchProgram

/-!
All finite programs use the same pair of periodic backgrounds.
An eventually periodic infinite program has a periodic western
exterior depending only on its instructions.
-/
namespace Rule30.MovingReel.March.Logic
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base same)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def finite (w : List Op) : Program := fun i=>w[i]?

theorem enough (w : List Op) : defined (finite w) w.length := by
  intro i h
  rw [finite,List.getElem?_eq_getElem h];simp

theorem blank (p : Program) (b : Bool) (j : Int) (h : 7≤j) : boot p b j=false := by
  rw [boot,if_neg (by omega),rightExterior _ _ h]

theorem exhausted (w : List Op) (b : Bool) :
    Base (run (boot (finite w) b) (26*w.length)) (position w.length) 252 := by
  intro j l
  have h := (execute (enough w) b).west (j-position w.length) (by omega)
  rw [station,view,show position w.length+(j-position w.length)=j by omega,
    field,if_pos (by simp [skip,finite]),stop] at h
  exact h

theorem fixed (w : List Op) (b : Bool) (j : Int) (h : j< -845*↑w.length) :
    boot (finite w) b j=bit (252+j) := by
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past (exhausted w b) j
    (by unfold position;omega)]
  apply same
  unfold position;omega

theorem part (w : List Op) (b : Bool) (k : Nat) (l : k≤w.length) :
    evaluate (finite w) b k=(w.take k).foldl (fun x c=>c.eval x) b := by
  induction k with
  | zero => simp [evaluate]
  | succ k ih =>
    have h : k<w.length := by omega
    rw [evaluate,ih (by omega),List.take_succ_eq_append_getElem h,List.foldl_append,
      List.foldl_cons,List.foldl_nil,show finite w k=some w[k] from List.getElem?_eq_getElem h]
    rfl

theorem answer (w : List Op) (b : Bool) :
    run (boot (finite w) b) (26*w.length) (position w.length+3)=
      w.foldl (fun x c=>c.eval x) b := by
  rw [read (enough w),part _ _ _ (Nat.le_refl _),List.take_length]

variable {p : Program} {n d : Nat}

theorem atEdge (b : Bool) (h : defined p n) (i : Int) (l : i< -39*↑n) :
    right (boot p b) (26*n) i=field (skip p n) (i+39*↑n) := by
  have e := (execute h b).west (i+39*↑n) (by omega)
  rw [station,view,show position n+(i+39*↑n)=i+↑(26*n:Nat) by unfold position;omega] at e
  exact e

def Infinite (p : Program) := ∀i,p i≠none
def Period (p : Program) (n d : Nat) := 0<d ∧ skip p (n+d)=skip p n

theorem periodic (a : Infinite p) (e : Period p n d) :
    ∃s r : Nat,0<r ∧ s+r≤2^(52*(n+d)) ∧
      ∀b j,j≤(-1:Int)-39*↑(n+d:Nat)-s → boot p b (j-r)=boot p b j := by
  have pos := e.1
  have h := determines (r:=boot p false) (a:= -1-39*↑(n+d:Nat)) (d:=39*d)
    (s:=26*n) (t:=26*(n+d)) (by omega) (by omega) (by
      intro i l
      rw [atEdge false (p:=p) (n:=n+d) (fun j _=>a j) i (by omega),
        atEdge false (p:=p) (n:=n) (fun j _=>a j) _ (by omega),e.2]
      congr 1;omega)
  obtain ⟨s,r,f,g,m⟩ := h.repeats
  rw [show 2*(26*(n+d))=52*(n+d) by omega] at g
  refine ⟨s,r,f,g,fun b j l=>?_⟩
  rw [independent p b false _ (by omega),independent p b false j (by omega),m j l]

end Rule30.MovingReel.March.Logic
