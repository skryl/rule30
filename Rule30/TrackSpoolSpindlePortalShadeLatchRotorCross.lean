import Rule30.TrackSpoolSpindlePortalShadeLatchRotorStock
import Rule30.BobbinRelayRailTwinStageFiveBreak

/-!
Two additional permutations split the parity classes of the
eight-state register. A third command has rank seven. Every
one of the nine raw cells is recovered, with an arbitrary
prepared continuation and no hypothesis on eastern arrivals.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Control

variable {x s : Tape} {n : Nat} {q : Index}
open Five.Break (Gate)

def mapQ (q : Index) : Index :=
  match q.val with
  | 0 => 2
  | 1 => 0
  | 2 => 7
  | 3 => 5
  | 4 => 6
  | 5 => 4
  | 6 => 1
  | _ => 3

def gateQ (q : Index) : Gate :=
  ⟨word q,9,129,0xb3c61d230ce5253b9eba16b8c0059484,9,word (mapQ q),
    digits "221020212210202121210212022102210221200022100202121212020202020020222102020021221212121"⟩

set_option maxHeartbeats 18000000 in
theorem checkQ (q : Index) : (gateQ q).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem goQ (l : 2≤n) (d : drop x n=join q ((gateQ 0).load s)) :
    drop (steps x 87) (n+129)=join (mapQ q) s := by
  obtain ⟨h,u⟩ := Stage.unpack d
  obtain ⟨a,v⟩ := Five.Break.Gate.run (s:=s) (checkQ q) l h u
  exact together a v

def mapT (q : Index) : Index :=
  match q.val with
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | 4 => 6
  | 5 => 5
  | 6 => 7
  | _ => 0

def gateT (q : Index) : Gate :=
  ⟨word q,9,135,0x142d0585207d7a2e8526e59ae4b4aa0044,9,word (mapT q),
    digits "2210202122102021212102120221022102212000221002020002212120202020202021210021222212121202020"⟩

set_option maxHeartbeats 18000000 in
theorem checkT (q : Index) : (gateT q).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem goT (l : 2≤n) (d : drop x n=join q ((gateT 0).load s)) :
    drop (steps x 91) (n+135)=join (mapT q) s := by
  obtain ⟨h,u⟩ := Stage.unpack d
  obtain ⟨a,v⟩ := Five.Break.Gate.run (s:=s) (checkT q) l h u
  exact together a v

def mapR (q : Index) : Index :=
  match q.val with
  | 0 => 7
  | 1 => 6
  | 2 => 3
  | 3 => 0
  | 4 => 7
  | 5 => 2
  | 6 => 5
  | _ => 4

def gateR (q : Index) : Gate :=
  ⟨word q,9,102,0x11b484eccd8c84fcd0cda08fc4,9,word (mapR q),
    digits "2210202122102021212102120221022102212000221002020002212120202020202021"⟩

set_option maxHeartbeats 18000000 in
theorem checkR (q : Index) : (gateR q).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem goR (l : 2≤n) (d : drop x n=join q ((gateR 0).load s)) :
    drop (steps x 70) (n+102)=join (mapR q) s := by
  obtain ⟨h,u⟩ := Stage.unpack d
  obtain ⟨a,v⟩ := Five.Break.Gate.run (s:=s) (checkR q) l h u
  exact together a v


inductive Act where
  | A
  | P
  | Q
  | T
  | R
  deriving DecidableEq

def Act.apply : Act → Index → Index
  | .A,q => q+1
  | .P,q => permute q
  | .Q,q => mapQ q
  | .T,q => mapT q
  | .R,q => mapR q

def Act.load : Act → Tape → Tape
  | .A => Op.advance.load
  | .P => Op.perm.load
  | .Q => (gateQ 0).load
  | .T => (gateT 0).load
  | .R => (gateR 0).load

def Act.width : Act → Nat
  | .A => 3
  | .P => 60
  | .Q => 129
  | .T => 135
  | .R => 102

def Act.ticks : Act → Nat
  | .A => 2
  | .P => 41
  | .Q => 87
  | .T => 91
  | .R => 70

theorem Act.go {c : Act} (l : 2≤n) (d : drop x n=join q (c.load s)) :
    drop (steps x c.ticks) (n+c.width)=join (c.apply q) s := by
  cases c with
  | A => exact Op.go (c:=.advance) l d
  | P => exact Op.go (c:=.perm) l d
  | Q => exact goQ l d
  | T => exact goT l d
  | R => exact goR l d

def load : List Act → Tape → Tape
  | [],s => s
  | c::g,s => c.load (load g s)
def ticks : List Act → Nat
  | [] => 0
  | c::g => c.ticks+ticks g
def width : List Act → Nat
  | [] => 0
  | c::g => c.width+width g
def run : List Act → Index → Index
  | [],q => q
  | c::g,q => run g (c.apply q)

theorem run_append (g h : List Act) (q : Index) :
    run (g++h) q=run h (run g q) := by
  induction g generalizing q with
  | nil => rfl
  | cons c g ih => exact ih _

theorem size_append (g h : List Act) :
    width (g++h)=width g+width h ∧ ticks (g++h)=ticks g+ticks h := by
  induction g with
  | nil => simp [width,ticks]
  | cons c g ih => simp only [List.cons_append,width,ticks,ih.1,ih.2,Nat.add_assoc,and_self]

theorem load_append (g h : List Act) (s : Tape) :
    load (g++h) s=load g (load h s) := by
  induction g with
  | nil => rfl
  | cons c g ih => rw [List.cons_append,load,ih,load]

theorem execute {g : List Act} (l : 2≤n) (d : drop x n=join q (load g s)) :
    drop (steps x (ticks g)) (n+width g)=join (run g q) s := by
  induction g generalizing x n q with
  | nil => exact d
  | cons c g ih =>
    rw [load] at d
    rw [ticks,width,run,steps_add,←Nat.add_assoc]
    exact ih (by omega) (Act.go l d)

theorem visit (z : List Bool) (b : Bool) (g h : List Act) (s : Tape) :
    drop (steps (seed z b (load (g++h) s)) (date z.length []+ticks g))
      (site z.length []+width g)=join (run g (encode (state z) b)) (load h s) := by
  rw [load_append,steps_add]
  exact execute (by unfold site;omega) (reach z b [] (load g (load h s)))

end Shade.Latch.Rotor.Control
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
