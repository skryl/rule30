import Rule30.CopperDuoScale

/-! A single setup tick and the common odd stride preserve the
address of the tap. Neither depends on the two input bits. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

private theorem oddChange {x : Row} {t : Nat} {d : Int}
    (h : Rightmost (frame x t) x d) {p : Nat} (u : p%2=1) :
    Rightmost (frame x (p*t)) x d := by
  have f : Returns x (d+1) t := fun i l => h.2 _ (by omega)
  have z : Returns x d (t+t) := by
    have v := f.twice
    rw [Int.add_sub_cancel] at v
    exact v
  have e : p*t=(t+t)*(p/2)+t := by
    rw [Nat.mul_comm (t+t),Nat.mul_add,←Nat.add_mul,←Nat.succ_mul,
      show (p/2+p/2).succ=p by omega]
  rw [e]
  have r := z.repeatAt (p/2) t
  exact ⟨by rw [r _ (by omega)];exact h.1,fun i l => (r _ (by omega)).trans (h.2 _ l)⟩

private theorem aheadOne (x : Row) (t : Nat) :
    run (frame x t) 1=frame (run x 1) t := by
  funext i
  have z := congrFun (Ruler.add x t 1) (i-↑(1:Nat))
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑(1:Nat)+(↑t+↑(1:Nat))=i+↑t by omega,Nat.add_comm t 1,run_add] at z
  exact z.symm

variable (q : Setup) (a b : Bool)

def launch := run (start q a b) 1

theorem crown : launch q a b (roof q+1)=true := by
  rw [launch,run,step,run,Int.add_sub_cancel,top,support q a b _ (by omega),
    support q a b _ (by omega)];rfl

theorem east (i : Int) (h : roof q+1<i) : launch q a b i=false := by
  rw [launch,run,step,run,support q a b _ (by omega),support q a b _ (by omega),
    support q a b _ (by omega)];rfl

def unit : Clock where
  x := launch q a b
  d := roof q+1
  P := 1
  E := 0
  B j := Copper.locate (launch q a b) (roof q+1) (west q-41) (2^j)
  H i l := by
    rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,
      east q a b (i+1) (by omega),east q a b (i+1+1) (by omega)]
    simp [localRule]
  L j := by
    have h : Lower (launch q a b) (west q-41) 6 :=
      (left q a b).west.next (left q a b).behind
    rw [Nat.one_mul]
    exact Copper.found h (by rw [topPosition];unfold Equal.west;omega) (nonzero j)

theorem physical : Rightmost (frame (launch q a b) (2^rank q.k)) (launch q a b) (pin q+1) := by
  have h := (rayed q (ahead q a b)).after 1
  rw [Int.natCast_one,aheadOne] at h
  exact h

variable {p : Nat} (g : p%2=1)

include g in
theorem change (j : Nat) :
    Rightmost (frame (launch q a b) (p*2^j)) (launch q a b) ((unit q a b).tap j) := by
  have v := (unit q a b).change j
  rw [Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul] at v
  exact oddChange v g

def clock (e : Nat) : Clock where
  x := launch q a b
  d := roof q+1
  P := p
  E := e
  B j := (unit q a b).distance j
  H i l := by
    have u := (unit q a b).fixed p i l
    rw [Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul] at u
    exact u
  L j := (change q a b g j).1

theorem tap (e : Nat) : (clock q a b g e).tap (rank q.k)=pin q+1 :=
  ((clock q a b g e).change (rank q.k)).unique (oddChange (physical q a b) g)

end Rule30.Copper.Duo
