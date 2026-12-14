import Rule30.QuickLibraryCode
import Rule30.QuickLibraryLoop

/-!
The remote input waits across a periodic interval of 7n sites. Commands
reach it from the left. At step n the result is back at the fixed
station, with the next address operation already in the initial row.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail Schedule packed rewind)
open FiniteDriver (Machine)
open Jump (saved)

def wait (n : Nat) := load.thenDo (times hold (2*n))
def wake (n : Nat) := 41+8*n
def arrival (n : Nat) := 41+98*n

def launch (n : Nat) (v : Bool) (x : Nat) (r : Rail) :=
  packed ((wait n).machine.run r) (payload false v x)

def station (n : Nat) (z : Row) := here z (-7*↑n)

theorem waiting (n : Nat) (v : Bool) (x : Nat) (r : Rail) :
    ready (run (launch n v x r) (wake n)) r v := by
  let p := times hold (2*n)
  obtain ⟨_,y,h,e⟩ := loaded false v x (p.machine.run r)
  have a := staying (2*n) true v
  rw [pair] at a
  obtain ⟨_,z,g,w⟩ := a r h
  have u : run (launch n v x r) 41=packed (p.machine.run r) y := by
    rw [launch,wait,Wire.thenDo,Machine.combine]
    exact e
  rw [show wake n=41+(times hold (2*n)).time by
    rw [wake,length,show hold.time=4 by rfl];omega,run_add,u,w]
  exact ⟨_,g,rfl⟩

private theorem chunk (r : Rail) (f g : Schedule) (s t d n : Nat)
    (e : ∀ j, j<d → f (s+j)=g (t+j)) :
    rewind r f s (d+n)=rewind (rewind r f (s+d) n) g t d := by
  induction d generalizing s t with
  | zero => rw [Nat.zero_add];rfl
  | succ d ih =>
    have a : f s=g t := e 0 (by omega)
    rw [Nat.succ_add,rewind,rewind,a,ih (s+1) (t+1) (by
      intro j l
      rw [show s+1+j=s+(j+1) by omega,show t+1+j=t+(j+1) by omega,e _ (by omega)]),
      show s+1+d=s+(d+1) by omega]

private theorem turns (r : Rail) (d j : Nat) :
    (times hold d).machine.run r=rewind r beat (4*j+1) (4*d) := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    have e (i : Nat) (l : i<4) : beat (4*j+1+i)=holdCmd (0+i) := by
      have q : beat (4*j+1+i)=beat (1+i) := by
        rw [beat,beat,show (4*j+1+i)%4=(1+i)%4 by omega]
      rw [q]
      exact (show ∀ i : Fin 4,beat (1+i.val)=holdCmd (0+i.val) by decide +kernel) ⟨i,l⟩
    rw [show 4*(d+1)=4+4*d by omega,chunk _ _ _ _ _ _ _ e,
      times,Wire.thenDo,Machine.combine,ih (j+1),hold,Wire.of,Mixer.scan,
      show 4*(j+1)+1=4*j+1+4 by omega]

theorem front (n : Nat) (r : Rail) (i : Nat) (l : i<wake n) :
    (wait n).machine.run r i=west 0 i := by
  have e (j : Nat) (_ : j<41) : beat (0+j)=loadCmd (0+j) := rfl
  have a := planted r 0 (41+4*(2*n)) i (by unfold wake at l;omega)
  rw [chunk _ _ _ _ _ _ _ e] at a
  rw [wait,Wire.thenDo,Machine.combine,turns r (2*n) 10,load,Wire.of,Mixer.scan]
  exact a

theorem gap (n : Nat) (v : Bool) (x : Nat) (r : Rail) (i : Int)
    (l : -(↑n:Int)-41<i) (h : i≤7*↑n) :
    station n (launch n v x r) i=Watched.wall 0 i := by
  let j := (7*↑n-i).toNat
  rw [station,here,launch,show -7*↑n+i= -↑j by unfold j;omega,
    Decade.west,front _ _ _ (by unfold j wake;omega),west,Watched.wall,Watched.wall,
    show (-↑j:Int)%7=i%7 by unfold j;omega]

theorem independent (n : Nat) (v : Bool) (x : Nat) (r s : Rail) (i : Int) (l : 0<i) :
    station n (launch n v x r) i=station n (launch n v x s) i := by
  by_cases h : i≤7*↑n
  · rw [gap _ _ _ _ _ (by omega) h,gap _ _ _ _ _ (by omega) h]
  simp only [station,here,launch,packed,if_neg (show ¬(-7*↑n+i≤0) by omega)]

theorem input (n : Nat) (v : Bool) (x : Nat) (r : Rail) (i : Int) :
    station n (launch n v x r) i=
      if i=7*↑n+23 then v else station n (launch n false x r) i := by
  rw [station,here,launch,literal _ false v]
  by_cases a : i=7*↑n+21
  · subst i
    rw [if_pos (by omega),if_neg (by omega),station,here,launch]
    exact (show packed ((wait n).machine.run r) (payload false false x)
        (-7*↑n+(7*↑n+21))=false by
      rw [literal _ false false,if_pos (by omega)]).symm
  simp only [station,here,launch,if_neg (show -7*↑n+i ≠ 21 by omega),show (-7*↑n+i=23)=(i=7*↑n+23) by apply propext;omega]

theorem arrived (z : Row) (n : Nat) :
    run (station n z) (arrival n)=frame (run z (wake n)) n := by
  rw [station,translated,frame,←run_add,show wake n+90*n=arrival n by unfold wake arrival;omega]

theorem ferry (n : Nat) (v : Bool) (x : Nat) {p : Tape} {r : Nat → Rail} (h : Wired p r) :
    ready (run (station n (launch n v x (r 0))) (arrival n)) (r n) (value p 0 v n) := by
  rw [arrived]
  have w := running h (waiting n v x (r 0)) n
  rw [Nat.zero_add] at w
  exact w

def locate (n : Nat) (e : Encoding) : Encoding where
  left := e.left
  right := e.right
  start w := e.start w+7*↑n
  data := e.data

theorem relocate (n : Nat) (e : Encoding) (w : List Bool) :
    (locate n e).row w=station n (e.row w) := by
  funext i
  simp only [locate,Encoding.row,station,here]
  simp only [show i<e.start w+7*↑n ↔ -7*↑n+i<e.start w by omega,
    show e.start w+7*↑n-i-1=e.start w-(-7*↑n+i)-1 by omega,
    show i-(e.start w+7*↑n)= -7*↑n+i-e.start w by omega]

theorem compiler (n : Nat) {p : Tape} {m : Nat} (h : ∀ i,p (i+(m+1))=p i) :
    ∃ e : Encoding, ∀ (v : Bool) (w : List Bool),
      let z := e.row (false::v::w)
      z=station n (launch n v (saved w) (rail p m 0)) ∧
      Running p (rail p m) 0 v (run (here z (7*↑n)) (wake n)) ∧
      ready (run z (arrival n)) (rail p m n) (value p 0 v n) := by
  obtain ⟨e,u⟩ := periodCode (Mixer.transmit (chain p 0 (m+1)) (wait n).machine)
  refine ⟨locate n e,?_⟩
  intro v w
  have g : (locate n e).row (false::v::w)=station n (launch n v (saved w) (rail p m 0)) := by
    rw [relocate,u,Mixer.pipe]
    rfl
  dsimp only
  rw [g]
  refine ⟨rfl,?_,ferry n v _ (connected h)⟩
  have b (z : Row) : here (station n z) (7*↑n)=z := by
    rw [station,twice]
    funext i
    rw [here,show -7*↑n+7*↑n+i=i by omega]
  rw [b]
  exact running (connected h) (waiting n v _ _)

end Rule30.Quick.Seven.Library.Carrier
