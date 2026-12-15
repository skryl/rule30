import Rule30.WatchHeadCanalCounterpointMirage

/-! Force the same two candidate contacts on each of the four
boards. These are diagnostic replays, never a step in the normal
alarm. In particular, editing a false parse can change the answer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

def race (u v : Bool) : List Stage :=
  [⟨42,[(3969,u)]⟩,⟨508,[(4467,v)]⟩]

def verdict (a b u v : Bool) : Result :=
  match a,b with
  | false,false => ⟨false,93,50⟩
  | false,true => if u then ⟨true,90,1202⟩ else ⟨false,92,257⟩
  | true,false =>
    if u then (if v then ⟨true,108,102⟩ else ⟨false,108,195⟩) else ⟨false,93,141⟩
  | true,true => if u then ⟨false,92,387⟩ else ⟨true,91,384⟩

def gate (a b u v : Bool) : Bool :=
  match a,b with
  | false,false => false
  | false,true => u
  | true,false => u && v
  | true,true => !u

def dual (n : Nat) (a b u v : Bool) := play (site n) (race u v) (board n a b)

def decoy : List Stage := [⟨46,[(3973,false)]⟩]
def altered (n : Nat) := play (site n) decoy (board n true false)

set_option maxRecDepth 18000
set_option maxHeartbeats 35000000
set_option Elab.async false

private theorem tables : ∀a b u v : Bool,
    verify (verdict a b u v) false (race u v) 0 (seed a b)=true := by
  decide +kernel

private theorem suppressed : verify ⟨false,93,853⟩ false decoy 0 (seed true false)=true := by
  decide +kernel

variable (n : Nat) (a b u v : Bool)

theorem diagnostic :
    (gate a b u v=true → Prime.Wire.Broken n (dual n a b u v)
      ((if a && b then 12674 else if a then 14585 else 13363)+129*n)) ∧
    (gate a b u v=false → Prime.Wire.regular n (dual n a b u v)) := by
  let z := verdict a b u v
  let k := cost z (race u v)
  have h : Reach (site n) 0 k z (dual n a b u v) := (checked (tables a b u v) _).1
  have s : z.send=gate a b u v := by cases a <;> cases b <;> cases u <;> cases v <;> rfl
  refine ⟨fun e => ?_,fun e => h.absent (s.trans e)⟩
  have p : k%13=(11+z.station)%13 ∧ 13≤k ∧
      k+129*z.station+1=(if a && b then 12674 else if a then 14585 else 13363) := by
    unfold k z
    cases a <;> cases b <;> cases u <;> cases v <;> first | contradiction | decide
  rw [←p.2.2,show k+129*z.station+1+129*n=k+129*(n+z.station)+1 by omega]
  exact h.first (s.trans e) p.1 p.2.1

theorem falseSingleton :
    let q := sender n true false
    Binary.parse q 3 (q.row 23) 2 [true]=true ∧ Binary.Mark q [2,1,0] 2 (q.row 23) ∧
    ¬Binary.Report q [2,1,0] 2 2 0 ∧
    time true false 0<46 ∧ 46<time true false 1 ∧
    run q.x 46 (site n+3974)=true ∧ Prime.Wire.regular n (altered n) := by
  let q := sender n true false
  have s : q.E+23=Binary.age 2 [true] := by change Binary.age 0 [true,false]+23=_;decide +kernel
  have l : [true].length≤Binary.capacity q 3 2 := by
    unfold Binary.capacity
    change 1≤Nat.log2 q.E+4
    omega
  have p := (Binary.parsed q (m:=3) s l _ _).mpr ⟨rfl,rfl⟩
  refine ⟨p,⟨_,[],rfl,p⟩,fun e => (by decide : 2≠command true)
    ((report n _ _ 2).mp e).2,by decide,by decide +kernel,?_,
    (checked suppressed _).1.absent rfl⟩
  change run (board n true false) 46 (site n+3974)=true
  rw [show site n+3974=site n+3918+↑(10:Nat)+↑(46:Nat) by omega]
  have g := (upperWord n true false).run 46 10
  unfold Ruler.frame at g
  rw [g]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
