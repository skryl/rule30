import Rule30.HiddenTileHollyFourFifoRun

/-! Any fixed infinite sequence of the four operations drives a
single raw trajectory. An eventually periodic sequence gives a
shared periodic western exterior. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo
open Recurrent (frame frame_zero frame_add)
open Routing.Op (LeftEq)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

abbrev Stream := Nat → Op
def setup (p : Stream) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => deck (p n) (setup p (n+1) k)
def tape (p : Stream) (n : Nat) : Row := fun j =>
  if j<0 then setup p n ((-j).toNat/950+1) j else false
def Live (x : Row) (p : Stream) (n : Nat) (i : Nibble) := Held x (tape p n) i
def queue (p : Stream) (n : Nat) (i : Nibble) : Nat → Nibble
  | 0 => i
  | k+1 => next (p (n+k)) (queue p n i k)
def pulse (x : Row) (k : Nat) := last (visit x (k+1))
def Repeats (p : Stream) (n s : Nat) := 0<s ∧ ∀k,n≤k → p (k+s)=p k

variable {x y : Row} {i : Nibble} {j : Int} {p : Stream} {n s : Nat}

theorem same (o : Op) (l : j<0) (h : ∀a,j+950≤a → a<0 → x a=y a) :
    deck o x j=deck o y j := by
  apply batchSame (keys o) (safe o) l
  rw [size]
  exact h

theorem stable (p : Stream) (n a b : Nat) (j : Int)
    (l : j<0) (u : -j≤950*↑a) (v : -j≤950*↑b) :
    setup p n a j=setup p n b j := by
  induction a generalizing n b j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [setup,setup]
      exact same _ l (fun _ _ q => ih _ _ _ q (by omega) (by omega))

theorem installed (p : Stream) (n : Nat) : LeftEq (tape p n) (deck (p n) (tape p (n+1))) := by
  intro i hi
  rw [tape,if_pos hi,setup]
  apply same _ hi
  intro k l q
  rw [tape,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem initial (p : Stream) (i : Nibble) :
    Live (loadAt (code i) (tape p 0)) p 0 i := loaded _ _

theorem Live.turn (h : Live x p n i) : Held x (deck (p n) (tape p (n+1))) i :=
  ⟨h.base.trans (installed p n),h.word⟩

theorem Live.after (h : Live x p n i) (k : Nat) :
    Live (visit x k) p (n+k) (queue p n i k) := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,frame_zero];exact h
  | succ k ih =>
    rw [visit,Nat.mul_succ,frame_add,queue]
    exact step ih.turn

theorem Live.incoming (h : Live x p n i) (k : Nat) :
    pulse x k=append (p (n+k)) (queue p n i k) := by
  rw [pulse,visit,Nat.mul_succ,frame_add]
  exact (transfer (h.after k).turn).2.2.2

theorem Live.recovered (h : Live x p n i) (k : Nat) :
    head (visit x (k+4))=pulse x k := by
  have a := (h.after (k+1)).cells.2.2.2
  have b := (h.after (k+4)).cells.1
  rw [queue,(update _ _).1,queue,(update _ _).2.1,queue,(update _ _).2.2.1] at b
  exact b.trans a.symm

theorem Live.exposed (h : Live x p n i) (k : Nat) :
    run x (650*(k+4)+5) (22-300*(↑k+4))=run x (650*(k+1)) (0-300*(↑k+1)) := by
  have a := h.recovered k
  unfold head pulse last visit frame at a
  have z (u v : Bool) : (!u)=(!v) ↔ u=v := by cases u <;> cases v <;> decide
  rw [Recurrent.translate,←run_add,z] at a
  rw [show 13*(50*(k+4))=650*(k+4) by omega,
      show 13*(50*(k+1))=650*(k+1) by omega,
      show (22:Int)-6*↑(50*(k+4):Nat)=22-300*(↑k+4) by omega,
      show (0:Int)-6*↑(50*(k+1):Nat)=0-300*(↑k+1) by omega] at a
  exact a

theorem Repeats.same (h : Repeats p n s) : tape p (n+s)=tape p n := by
  have a (m k : Nat) (l : n≤k) : setup p (k+s) m=setup p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [setup,setup,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext j
  rw [tape,tape,a _ n (by omega)]

theorem Repeats.returned (h : Repeats p n s) (g : Live x p 0 i) (j : Int)
    (l : j≤ -1-950*↑(n+s)) :
    right x (650*(n+s)) j=right x (650*n) (j+↑(950*s:Nat)) := by
  let z := j+950*↑(n+s)
  have u := (g.after (n+s)).base z (by unfold z;omega)
  have v := (g.after n).base z (by unfold z;omega)
  rw [Nat.zero_add,h.same] at u
  rw [Nat.zero_add] at v
  unfold visit frame at u v
  have a := u.trans v.symm
  rw [show 13*(50*(n+s))=650*(n+s) by omega,
      show 13*(50*n)=650*n by omega,
      show z-6*↑(50*(n+s):Nat)=j+↑(650*(n+s):Nat) by unfold z;omega,
      show z-6*↑(50*n:Nat)=j+↑(950*s:Nat)+↑(650*n:Nat) by unfold z;omega] at a
  exact a

theorem Repeats.exterior (h : Repeats p n s) : ∃a d,0<d ∧ Exterior (tape p 0) a d := by
  have h0 := h.1
  have r := determines (d:=950*s) (by omega)
    (t:=650*(n+s)) (s:=650*n) (by omega) (h.returned (initial p 0))
  obtain ⟨a,d,l,_,w⟩ := r.repeats
  refine ⟨950*(n+s)+a,d,l,?_⟩
  intro k
  rw [show (-1:Int)-↑(950*(n+s)+a+k+d)= -1-↑(950*(n+s)+a+k)-↑d by omega]
  have z := w (-1-↑(950*(n+s)+a+k)) (by omega)
  rwa [loadAt,loadAt,if_pos (by omega),if_pos (by omega)] at z

end Rule30.HiddenTile.Holly.Home.Four.Fifo
