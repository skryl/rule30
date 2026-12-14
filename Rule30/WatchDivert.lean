import Rule30.WatchImpulse

/-!
Use the high digit as the release predicate. For every crossing at
least five units from the end, changing one cell reverses whether
the stationary detector ever reports.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store
open Gates (Op result)

def upper : Op := 12

private theorem same (n x y : Nat) : Match (pack n x) (pack n y) (12*n) := by
  intro i hi
  have a (z : Nat) : (pack n z).testBit i=(1992:Nat).testBit (i%12) := by
    have k : Match (pack n z >>> (12*(i/12))) 1992 12 :=
      Match.same (count n z (by omega))
    have e := k (i%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(i/12)+i%12=i by omega] at e
    exact e
  exact (a x).trans (a y).symm

def site (d : Nat) (u v : Bool) : Int := 1+↑(12*d+address u v)

theorem flip_word (g : Op) (d r x : Nat) (u v : Bool) (cs : List Nat) :
    flip (start g d r x cs) (site d u v)=start g d r (perturb x u v) cs := by
  unfold site
  funext i
  rw [flip]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),start,start,launchBits,launchBits,Control.left,Control.left]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases lt : j<12*d
  · rw [if_neg (by omega),start,start,launchBits,launchBits,Control.right,Control.right]
    exact same _ _ _ j lt
  obtain ⟨k,rfl⟩ : ∃ k,j=12*d+k := ⟨j-12*d,by omega⟩
  rw [sites,sites,perturb,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : k=address u v
  · rw [if_pos (by omega)];simp [a]
  rw [if_neg (by omega)]
  simp [a,Ne.symm a]

variable {x d : Nat} {u v : Bool}

theorem test_upper (a : x.testBit 0=true) (h : Word (after x d) u v) :
    alarm.eventually (start upper d d x probe) ↔ v=true := by
  obtain ⟨p,q⟩ := arrive a h upper probe
  rw [q.eventual]
  rw [show result upper u v=v by cases u <;> cases v <;> decide] at p
  cases v
  · exact iff_of_false (skip p.value) (by decide)
  exact iff_of_true ⟨_,(take p.value).1⟩ rfl

theorem reversal (h : Word x u v) (n : Nat) :
    let d := 5+n
    let s := start upper d d x probe
    let i := site d u v
    s i=(u ^^ v) ∧ (alarm.eventually (flip s i) ↔ ¬alarm.eventually s) := by
  have a : (perturb x u v).testBit 0=true := by
    rw [perturb,Nat.testBit_xor,h.tag.odd]
    cases u <;> cases v <;> decide
  obtain ⟨j,k⟩ := opposed h n
  dsimp only
  rw [flip_word,test_upper h.tag.odd j,test_upper a k,site,sites,
    Match.same (n:=45) h _ (show address u v<45 by cases u <;> cases v <;> decide)]
  refine ⟨?_,?_⟩
  · cases u <;> cases v <;> decide
  cases second u v (5+n) <;> decide

theorem decisive (h : Pair.Has x u v) (r k : Nat) :
    let d := 5+k+r
    let s := start upper (d+4) (d+4) x probe
    let z := run s (120+30*r)
    let a := z (port (5+k))
    let b := z (carry (5+k))
    let i := site (5+k) a b
    z i=(a ^^ b) ∧ (alarm.eventually (flip z i) ↔ ¬alarm.eventually s) := by
  have t := paired (Pair.odd h) upper (r+4) (5+k) (5+k) probe
  rw [show 5+k+(r+4)=5+k+r+4 by omega,show r+4+(5+k)=5+k+r+4 by omega,
    show 30*(r+4)=120+30*r by omega,show r+4=4+r by omega,after_add] at t
  have e := (Pair.acquired h).advance r
  dsimp only
  rw [t.eq,t.eventual,
    show port (5+k)=1+↑(12*(5+k)+3) by unfold port;omega,
    show carry (5+k)=1+↑(12*(5+k)+28) by unfold carry;omega,sites,sites,
    e.value.1,e.value.2]
  exact reversal e k

end Rule30.Watched.Control.Twelve.Quarter
