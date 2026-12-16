import Rule30.MovingReelLoop
import Rule30.PacketSpatial

/-! An eventually periodic mode stream admits a periodic initial
western exterior. In fixed mode the four recurrent states cycle
on one common program and the chosen input fixes their phase. -/
namespace Rule30.MovingReel
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Period (p : Modes) (n d : Nat) :=
  0<d ∧ ∀ k,n≤k → select p (k+d)=select p k

def plain : Modes := fun _ => false

theorem plain.low (k : Nat) : select plain k=false := by cases k <;> rfl
theorem plain.period : Period plain 0 1 :=
  ⟨by decide,fun k _ => (plain.low _).trans (plain.low k).symm⟩

variable {p : Modes} {n d : Nat} {x : Row} {s : Register}

theorem Period.same (h : Period p n d) : drive p (n+d)=drive p n := by
  have a (m k : Nat) (l : n≤k) : write p (k+d) m=write p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [write,write,show k+d+1=k+1+d by omega,ih _ (by omega),h.2 k l]
  funext i
  rw [drive,drive,a _ n (by omega)]

theorem Running.field (g : Running (station x) p s)
    (k : Nat) (i : Int) (l : i< -150653-22*↑k) :
    right x (date k) i=drive p k (i+150653+22*↑k) := by
  have a := (g.each k).1 (i+150653+22*↑k) (by omega)
  rw [physicalLap,position] at a
  rw [right,show i+↑(date k)= -47572-8*↑k+(i+150653+22*↑k) by unfold date;omega]
  exact a

theorem Period.west (h : Period p n d) (g : Running (station x) p s) :
    ∃ u r : Nat,0<r ∧ ∀ i≤(-150654:Int)-22*↑(n+d:Nat)-u,x (i-r)=x i := by
  have m := h.1
  have w := determines (r:=x) (a:=(-150654:Int)-22*↑(n+d:Nat))
    (d:=22*d) (by omega) (t:=date (n+d)) (s:=date n) (by unfold date;omega) (by
      intro i l
      rw [g.field _ _ (by omega),g.field _ _ (by omega),h.same]
      congr 1
      omega)
  obtain ⟨u,r,l,_,e⟩ := w.repeats
  exact ⟨u,r,l,e⟩

theorem loop.periodic (a b c d e : Bool) (h : Period p n d') :
    (∃ u r : Nat,0<r ∧ ∀ i≤(-150654:Int)-22*↑(n+d':Nat)-u,
      loop a b c d e p (i-r)=loop a b c d e p i) ∧
    (∀ i≥57,loop a b c d e p i=false) := by
  refine ⟨h.west (loop.running a b c d e p),?_⟩
  intro i hi
  rw [loop,layout,if_neg (by omega),if_neg (by omega)]

theorem Register.orbit (s : Register) (k : Nat) :
    s.current plain (k+1)=(s.current plain k).next false := by
  rw [Register.current,plain.low]

theorem Register.four (s : Register) (k : Nat) :
    s.current plain (k+5)=s.current plain (k+1) ∧
    s.current plain (k+3)≠s.current plain (k+1) := by
  rw [Register.orbit,Register.orbit,Register.orbit,Register.orbit,Register.orbit]
  have h (v : Register) :
      ((((v.next false).next false).next false).next false).next false=v.next false ∧
      ((v.next false).next false).next false≠v.next false := by
    cases v;decide +revert
  exact h _

end Rule30.MovingReel
