import Rule30.DoubleRelayBobbinTrackHeddleTrioRepeat

/-! A nonempty cyclic list of triples [01, 1, c1]. Its full queue at every step can be described by one state bit at each triple boundary. Only the last appendant has a programmable cell. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Drive
structure Deck where
  size : Nat
  positive : 0<size
  data : Fin size → Bool

namespace Deck
variable (d : Deck)

def command (n : Nat) := d.data ⟨n%d.size,Nat.mod_lt _ d.positive⟩
def group (i : Nat) := i/(3:Nat)
def rule (i : Nat) := if i%3=0 then [false,true] else
  if i%3=1 then [true] else [d.command (group i),true]
def table : Program := ⟨3*d.size,Nat.mul_pos (by decide) d.positive,fun j => d.rule j.val⟩
def cursor (k : Nat) : Fin d.table.size := ⟨k%d.table.size,Nat.mod_lt _ d.table.positive⟩
def cfg (k : Nat) (w : List Bool) : Config d.table := ⟨d.cursor k,w⟩

theorem rules (n : Nat) :
    d.table.rules (d.cursor (3*n))=[false,true] ∧
    d.table.rules (d.cursor (3*n+1))=[true] ∧
    d.table.rules (d.cursor (3*n+2))=[d.command n,true] := by
  have e (i : Nat) (l : i<3) : (3*n+i)%(3*d.size)=3*(n%d.size)+i := by
    have r := Nat.mod_lt n d.positive
    conv => lhs;arg 1;arg 1;arg 2;rw [←Nat.mod_add_div n d.size]
    rw [Nat.mul_add,←Nat.mul_assoc,show 3*(n%d.size)+3*d.size*(n/d.size)+i=
      3*(n%d.size)+i+3*d.size*(n/d.size) by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  change d.rule (3*n%(3*d.size))=_ ∧ d.rule ((3*n+1)%(3*d.size))=_ ∧
    d.rule ((3*n+2)%(3*d.size))=_
  rw [show 3*n%(3*d.size)=3*(n%d.size) by simpa using e 0 (by decide),
    e 1 (by decide),e 2 (by decide)]
  simp [rule,group,show (3*(n%d.size)+1)%3=1 by omega,
    show (3*(n%d.size)+2)%3=2 by omega,show (3*(n%d.size)+2)/3=n%d.size by omega,
    command]

theorem rotate (i : Nat) (a : Bool) (w : List Bool) :
    CTS.next (d.cfg i (a::w))=d.cfg (i+1)
      (if a then w ++ d.table.rules (d.cursor i) else w) := by
  simp [cfg,CTS.next,cursor,Nat.mod_add_mod]

def atStart (n : Nat) (b : Bool) := d.cfg (3*n) [b,true]
def atMid (n : Nat) (b : Bool) := d.cfg (3*n+1) (mid b).tape
def atEnd (n : Nat) (b : Bool) := d.cfg (3*n+2) (last b).tape

theorem pop (n : Nat) (b : Bool) :
    CTS.next (d.atStart n b)=d.atMid n b ∧
    CTS.next (d.atMid n b)=d.atEnd n b ∧
    CTS.next (d.atEnd n b)=d.atStart (n+1) (b || d.command n) := by
  obtain ⟨p,q,r⟩ := d.rules n
  cases b <;> simp [atStart,atMid,atEnd,mid,last,rotate,p,q,r,Nat.mul_succ]
end Deck

end Drive

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
