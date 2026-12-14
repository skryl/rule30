import Rule30.CompassFourCrossing

/-!
A signed integer register Y and a four-state register X on the
same whole-row orbit. Y can increase, hold or toggle its low bit.
X can reverse according to Y's parity. The source machine stops
at X=3 and Y=0. The standalone Rule 30 trajectory remains defined
after a report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Counter (key place advance horizontal)

structure Registers where
  x : Fin 4
  b : Bool
  high : Int
  deriving DecidableEq, Repr

def Registers.y (p : Registers) := 2*p.high+p.b.toNat

def input (x : Fin 4) (y : Int) : Registers := ⟨x,decide (y%2=1),y/2⟩

theorem input.exact (x : Fin 4) (y : Int) : (input x y).x=x ∧ (input x y).y=y := by
  refine ⟨rfl,?_⟩
  by_cases h : y%2=1 <;> simp [Registers.y,input,h] <;> omega

def next (p : Registers) : Registers where
  x := advance p.x p.b
  b := p.b ^^ decide (p.x.val%2=0)
  high := p.high + (if p.x.val=0 ∧ p.b then 1 else 0)

theorem arithmetic (p : Registers) :
    (next p).x.val=(p.x.val+(if p.x.val%2=1 ∧ p.y%2=1 then 3 else 1))%4 ∧
    (next p).y=if p.x.val=0 then p.y+1 else if p.x.val=2 then
      (if p.y%2=0 then p.y+1 else p.y-1) else p.y := by
  rcases p with ⟨⟨x,h⟩,b,n⟩
  have even : (2*n)%2=0 := by omega
  have odd : (2*n+1)%2=1 := by omega
  have u : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [next,advance,Registers.y,Bool.toNat,Fin.ext_iff,even,odd] <;> omega

def rank (p : Registers) := 8*p.high+(place p.x p.b:Int)-4

theorem rank.next (p : Registers) : rank (Signed.next p)=rank p+1 := by
  have table (x : Fin 4) (b : Bool) :
      8*(if x.val=0 ∧ b then (1:Int) else 0)+
        ↑(place (advance x b) (b ^^ decide (x.val%2=0)))=(place x b:Int)+1 :=
    by decide +revert +kernel
  have e := table p.x p.b
  simp only [rank,Signed.next]
  omega

theorem rank.inj {p q : Registers} (h : rank p=rank q) : p=q := by
  rcases p with ⟨x,b,m⟩
  rcases q with ⟨y,c,n⟩
  have lt (z : Fin 4) (d : Bool) : place z d<8 := by decide +revert +kernel
  have a := lt x b
  have g := lt y c
  change 8*m+(place x b:Int)-4=8*n+(place y c:Int)-4 at h
  have e (x y : Fin 4) (b c : Bool) : place x b=place y c → x=y ∧ b=c := by
    decide +revert +kernel
  obtain ⟨rfl,rfl⟩ := e x y b c (by omega)
  rw [show m=n by omega]

theorem rank.after (p : Registers) (n : Nat) :
    rank (iterateSource Signed.next p n)=rank p+n := by
  induction n generalizing p with
  | zero => simp [iterateSource]
  | succ n ih => rw [iterateSource,ih,rank.next];omega

theorem growth (p : Registers) (m : Nat) :
    iterateSource next p (8*m)={p with high := p.high+m} := by
  apply rank.inj
  rw [rank.after]
  simp only [rank]
  omega

def Registers.raw (p : Registers) : State :=
  ⟨decide (p.x.val%2=1),p.b,decide (2≤p.x.val),decide (p.high%2=0)⟩

def low (s : State) := 2*(!s.c).toNat+s.b.toNat

theorem raw.x (p : Registers) : horizontal p.raw=p.x := by
  have e (x : Fin 4) : horizontal ⟨decide (x.val%2=1),false,decide (2≤x.val),false⟩=x :=
    by decide +revert +kernel
  exact e p.x

theorem raw.y (p : Registers) : (low p.raw:Int)=p.y%4 := by
  rcases p with ⟨x,b,m⟩
  by_cases h : m%2=0 <;> cases b <;> simp [low,Registers.raw,Registers.y,h] <;> omega

theorem raw.phase (s : State) : orbit key start ((Counter.phase s+4)%16)=s := by
  rcases s with ⟨d,b,a,c⟩
  decide +revert +kernel

theorem raw.rank (p : Registers) :
    (Signed.rank p%16).toNat=(Counter.phase p.raw+4)%16 := by
  rw [Counter.phase,raw.x]
  by_cases h : p.high%2=0 <;> simp [Registers.raw,Signed.rank,h] <;> omega

theorem page.registers (p : Registers) : Ready (page (rank p)) key p.raw := by
  have h := page.ready (rank p)
  rw [raw.rank,raw.phase] at h
  exact h

def install (p : Registers) := world (rank p)

theorem forever (p : Registers) (n : Nat) :
    run (install p) (512*n)=install (iterateSource next p n) := by
  rw [install,install,rank.after,world.after]

theorem read_at (p : Registers) :
    let x := fun j => install p (512*rank p+j)
    Ready x key p.raw ∧ horizontal (read x)=p.x ∧ (low (read x):Int)=p.y%4 := by
  have e : (fun j => install p (512*rank p+j))=page (rank p) := by
    funext j
    rw [install,world,show 512*rank p+j-512*rank p=j by omega]
  dsimp only
  rw [e,(page.registers p).bits]
  exact ⟨page.registers p,raw.x p,raw.y p⟩

def stop (p : Registers) := p.x=3 ∧ p.y=0

theorem stop.iff (p : Registers) : stop p ↔ rank p=0 := by
  have e : rank (input 3 0)=0 := by decide
  constructor
  · rcases p with ⟨x,b,m⟩
    rintro ⟨h,y⟩
    change x=3 at h
    cases b <;> simp [Registers.y] at y
    · rw [h,show m=0 by omega];exact e
    omega
  intro h
  rw [rank.inj (h.trans e.symm)]
  unfold stop
  decide

def sim : Simulation next stop alarm where
  Rel p x := x=install p
  finish := by
    rintro p x rfl h
    rw [install,crossing,(stop.iff _).mp h]
    omega
  advance := by
    rintro p x rfl h
    refine ⟨512,by decide,?_,?_⟩
    · rw [install,install,rank.next,show 512=512*1 by decide,world.after]
      rfl
    intro t ht q
    have k := (alarm.exact _ _).mp q
    apply h
    rw [stop.iff]
    omega

theorem exact_halt (p : Registers) :
    Halts next stop p ↔ alarm.eventually (install p) :=
  sim.correct (show sim.Rel p (install p) from rfl)

theorem outcome (p : Registers) : alarm.eventually (install p) ↔ rank p≤0 :=
  crossing _

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
