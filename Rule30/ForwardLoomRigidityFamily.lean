import Rule30.ForwardLoomRigidityTable

/-! The carrier phases form three closed families. There is no
time shift that complements a whole vertical trace in any family. -/
namespace Rule30.ForwardLoom.Rigidity
open Ruler (frame)

inductive Family where
  | first18 | second18 | first20 | second20 | single28
  deriving DecidableEq

namespace Family

def lane : Family → Lane
  | first18 => k18a
  | second18 => k18b
  | first20 => k20a
  | second20 => k20b
  | single28 => k28a

def output : Family → Nat
  | first18 => 0x356ac
  | second18 => 0x2a96a
  | first20 => 0xa972e
  | second20 => 0xa98a9
  | single28 => 0xb1a5d4a

def lag : Family → Nat
  | first18 => 6
  | second18 => 10
  | first20 => 4
  | second20 => 1
  | single28 => 2

def look : Family → Nat
  | first18 => 8
  | second18 => 31
  | first20 => 6
  | second20 => 2
  | single28 => 2

def next : Family → Family
  | first18 => second18
  | second18 => first18
  | first20 => second20
  | second20 => first20
  | single28 => single28

def shift : Family → Nat
  | first18 => 0
  | second18 => 13
  | first20 => 0
  | second20 => 5
  | single28 => 11

variable (s : Family)

theorem forced : Forces s.lane s.output s.lag s.look := by
  cases s
  · exact forcek18a
  · exact forcek18b
  · exact forcek20a
  · exact forcek20b
  exact forcek28a

theorem period : s.next.lane.k=s.lane.k := by cases s <;> rfl

theorem positive : 0<s.lane.k := by cases s <;> decide

theorem transition : ∀ p : Fin s.lane.k,
    s.lane.b.testBit p.val=s.next.lane.a.testBit ((p.val+s.shift)%s.lane.k) ∧
    s.output.testBit p.val=s.next.lane.b.testBit ((p.val+s.shift)%s.lane.k) := by
  cases s <;> decide +kernel

theorem overlap : ∀ h : Fin s.lane.k, ¬∀ p : Fin s.lane.k,
    s.lane.a.testBit p.val≠s.lane.a.testBit ((p.val+h.val)%s.lane.k) := by
  cases s <;> decide +kernel

theorem advance {x : Row} {j : Int} {d start stop : Nat}
    (h : Window x j s.lane d start stop) (t : Nat) (ht : start+s.lag≤t) (endAt : t+s.look≤stop) :
    frame x t (j+1-2)=s.next.lane.a.testBit ((d+s.shift+t)%s.next.lane.k) ∧
      frame x t (j+1-1)=s.next.lane.b.testBit ((d+s.shift+t)%s.next.lane.k) := by
  obtain ⟨u,v⟩ := s.transition ⟨(d+t)%s.lane.k,Nat.mod_lt _ s.positive⟩
  dsimp only at u v
  rw [Nat.mod_add_mod,show d+t+s.shift=d+s.shift+t by omega] at u v
  rw [show j+1-2=j-1 by omega,show j+1-1=j by omega,s.period,
    (h t (by omega) (by omega)).2,s.forced x j d start stop h t ht endAt]
  exact ⟨u,v⟩

theorem extend {x : Row} {j : Int} {d start : Nat} (h : Align x j s.lane d start) :
    Align x (j+1) s.next.lane (d+s.shift) (start+s.lag) :=
  fun t ht => s.advance (fun u hu _ => h u hu) t ht (Nat.le_refl _)

theorem spread {x : Row} {j : Int} {d start : Nat} (h : Align x j s.lane d start)
    (i : Int) (l : j-2≤i) :
    ∃ (f : Family) (e n : Nat), f.lane.k=s.lane.k ∧ n≤start+10*(i+2-j).toNat ∧
      Align x (i+2) f.lane e n := by
  suffices r : ∀m : Nat, ∃ (f : Family) (e n : Nat), f.lane.k=s.lane.k ∧
      n≤start+10*m ∧ Align x (j+↑m) f.lane e n by
    simpa only [show j+↑(i+2-j).toNat=i+2 by omega] using r (i+2-j).toNat
  intro m
  induction m with
  | zero => exact ⟨s,d,start,rfl,by omega,by simpa using h⟩
  | succ m ih =>
    obtain ⟨f,e,n,p,b,t⟩ := ih
    have a : f.lag≤10 := by cases f <;> decide
    rw [show j+↑(m+1:Nat)=j+↑m+1 by omega]
    exact ⟨f.next,_,_,f.period.trans p,by omega,f.extend t⟩

end Family
end Rule30.ForwardLoom.Rigidity
