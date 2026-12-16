import Rule30.HiddenTileHollyNineSecond
import Rule30.HiddenTileHollySupply

/-! A return carrying all nine phases. Additional moving commands
can be split between launch and arrival without changing the time or
position of the next visit. The schedule is independent of the phase. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Recurrent (frame)
open Fir (view)
open Routing.Op (LeftEq)

def issue (b : Bool) (n : Nat) (y : Row) := Launch (arm n (batch (landing b) y))
def Flight (b : Bool) (x : Row) (n : Nat) (i : Phase) (y : Row) :=
  64≤n ∧ Held x (issue b n y) i

variable {b : Bool} {x y : Row} {i : Phase} {n : Nat}

theorem Flight.launching (g : Flight b x n i y) :
    Launched (start x) n i (batch (landing b) y) := by
  obtain ⟨h,z⟩ := launch (y:=arm n (batch (landing b) y)) g.2
  exact ⟨g.1,h,z⟩

theorem Flight.received (g : Flight b x n i y) :
    Held (frame (port (start x) n) (landing b).length) y (landedPhase b i) :=
  receipt b ⟨g.launching.receive.1,g.launching.receive.2⟩

theorem Flight.read (g : Flight b x n i y) :
    Held (view (run x (1847+10*n+13*(landing b).length)) (↑n-971-6*↑(landing b).length)) y (landedPhase b i) := by
  have e : frame (port (start x) n) (landing b).length=view (run x (1847+10*n+13*(landing b).length)) (↑n-971-6*↑(landing b).length) := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [←e]
  exact g.received

structure Op where
  alt : Bool
  pre : Code
  post : Code
  fits : cost pre + cost post + (landing alt).length = 10

def effect (o : Op) (i : Phase) := apply o.post (landedPhase o.alt (apply o.pre i))
def turn (o : Op) (y : Row) := load o.pre (issue o.alt 1031 (load o.post y))
def period : Nat := 12287

theorem returned {o : Op} (g : Held x (turn o y) i) :
    Held (run x period) y (effect o i) := by
  have a : Flight o.alt (frame x (cost o.pre)) 1031 (apply o.pre i) (load o.post y) :=
    ⟨by decide,Held.step (a:=o.pre) g⟩
  have b := Held.step (a:=o.post) (y:=y) a.read
  have e : frame (view (run (frame x (cost o.pre)) (1847+10*1031+13*(landing o.alt).length))
      (↑(1031:Nat)-971-6*↑(landing o.alt).length)) (cost o.post)=run x period := by
    have h := o.fits
    have q : frame x (cost o.pre)=view (run x (13*cost o.pre)) (-6*↑(cost o.pre)) := by
      funext j
      rw [frame,view]
      congr 1 <;> omega
    funext j
    rw [q,frame,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view]
    unfold period;congr 1 <;> omega
  rwa [e] at b

def place (y : Row) (i : Phase) : Row :=
  fun j => if j<0 then y j else (data i).testBit j.toNat

theorem placed (y : Row) (i : Phase) : Held (place y i) y i := by
  constructor
  · intro j h
    exact if_pos h
  intro j _
  simp [place,show ¬(↑j:Int)<0 by omega]

def shows (x : Row) (i : Phase) :=
  ∀j : Fin 11,j.val<width i → x ↑j.val=(data i).testBit j.val

theorem observed (g : Held x y i) (k : Phase) : shows x k ↔ k=i := by
  constructor
  · intro h
    have unique : ∀a b : Phase,(∀j : Fin 11,j.val<width a → j.val<width b →
        (data a).testBit j.val=(data b).testBit j.val) → a=b := by decide +kernel
    apply unique
    intro j u v
    simpa only [Int.zero_add] using (h j u).symm.trans (by simpa using (g.word j.val v).symm)
  rintro rfl j l
  simpa using (g.word j.val l).symm

variable {j : Int}

theorem armSame (n : Nat)
    (h : ∀k,j+1177+9*↑n≤k → k<0 → x k=y k) :
    arm n x j=arm n y j := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro w p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

theorem turnSame (o : Op) (l : j<0)
    (h : ∀k,j+12287≤k → k<0 → x k=y k) :
    turn o x j=turn o y j := by
  rw [turn,turn,issue,issue,Launch,Launch]
  apply loadSame o.pre l
  intro i m z
  apply batchSame send outgoing z
  intro w p _
  change i+19*↑(19:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 1031
    intro u c d
    apply batchSame (landing o.alt) (landing.safe _) d
    intro v e g
    apply loadSame o.post g
    intro k r s
    have f := o.fits
    exact h _ (by omega) s
  rfl

end Rule30.HiddenTile.Holly.Home.Nine
