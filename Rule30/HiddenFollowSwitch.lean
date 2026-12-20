import Rule30.HiddenFollowAlarm

/-!
At their respective read ticks the address and each of the two
stored bits are confined to a single ordinary cell. Toggling that
cell produces the entire row of another unedited run. The comparison
applies to all subsequent ticks, including those after the alarm.
-/
namespace Rule30.HiddenFollow
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open Register (detector)

variable {n : Nat} {q a b c r d e f : Bool} {t k : Nat} {x y : Row}

theorem Prepared.west (h : Prepared x n q a b c) (g : Prepared y n r d e f)
    (l : t≤62) (i : Int) (u : i<origin n) : frame x t i=frame y t i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,h.2 i u,g.2 i u]
  | succ t ih =>
    have z (j : Int) (v : j<origin n+2) : frame x t j=frame y t j := by
      by_cases w : j<origin n
      · exact ih (by omega) _ w
      rw [show j=origin n+↑(j-origin n).toNat by omega,
        h.1.pair t (by omega) _ (by omega),g.1.pair t (by omega) _ (by omega)]
    rw [advance,advance,z _ (by omega),z _ (by omega),z _ (by omega)]

theorem high (n : Nat) (q a b c r d e f : Bool) (i : Int) (l : origin n+81≤i) :
    input n q a b c i=input n r d e f i := by
  by_cases h : origin n+159≤i
  · rw [input,input,east _ _ _ h,east _ _ _ h]
  have u : ∀ q a b c, bits q a b c >>> 81 = bits false false false false >>> 81 := by
    decide +kernel
  rw [show i=origin n+↑(i-origin n).toNat by omega,(installed n q a b c).1 _ (by omega),
    (installed n r d e f).1 _ (by omega),show (i-origin n).toNat=81+((i-origin n).toNat-81) by omega,
    ← Nat.testBit_shiftRight,← Nat.testBit_shiftRight,u q a b c,u r d e f]

def flip (x : Row) (i : Int) := put x i (!x i)

theorem exclusive (n : Nat) (h : t≤36) (l : k≤80)
    (u : play (bits q a b c) t ^^^ play (bits r d e f) t = 2^k) :
    flip (run (input n q a b c) t) (origin n+↑(k+t)) = run (input n r d e f) t := by
  have p := installed n q a b c
  have w := installed n r d e f
  have tog (i : Int) :
      (frame (input n q a b c) t i ^^ frame (input n r d e f) t i)=decide (i=origin n+↑k) := by
    by_cases v : i<origin n
    · rw [p.west w (by omega) _ v,decide_eq_false (by omega),Bool.xor_self]
    by_cases z : origin n+81≤i
    · rw [Ruler.same (high n q a b c r d e f) t i z,decide_eq_false (by omega),Bool.xor_self]
    rw [show i=origin n+↑(i-origin n).toNat by omega,(evolve p.1 t) _ (by omega),
      (evolve w.1 t) _ (by omega),← Nat.testBit_xor,u,Nat.testBit_two_pow]
    by_cases g : k=(i-origin n).toNat
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  funext j
  have g := tog (j-↑t)
  rw [frame,frame,Int.sub_add_cancel] at g
  rw [flip,put]
  split
  · rename_i h
    subst j
    rw [decide_eq_true (by omega)] at g
    exact (show ∀ a b : Bool, (a ^^ b)=true → (!a)=b by decide) _ _ g
  rw [decide_eq_false (by omega)] at g
  exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ g

theorem changes : ∀ q a b c,
    (bits q a b c ^^^ bits (!q) a b c = 2^76) ∧
    (play (bits q a b c) 1 ^^^ play (bits q (!a) b c) 1=2^80) ∧
    (play (bits q a b c) 10 ^^^ play (bits q a (!b) c) 10=2^48) ∧
    (play (bits q a b c) 36 ^^^ play (bits q a b (!c)) 36=2^16) := by decide +kernel

theorem switches (n : Nat) (q a b c : Bool) :
    let z := input n q a b c
    let j := origin n
    flip z (j+76)=input n (!q) a b c ∧
    flip (run z 1) (j+81)=run (input n q (!a) b c) 1 ∧
    flip (run z 10) (j+58)=run (input n q a (!b) c) 10 ∧
    flip (run z 36) (j+52)=run (input n q a b (!c)) 36 := by
  obtain ⟨p,v,g,w⟩ := changes q a b c
  exact ⟨exclusive (q:=q) (a:=a) (b:=b) (c:=c) (r:=!q) (d:=a) (e:=b) (f:=c)
    (t:=0) (k:=76) n (by decide) (by decide) p,
    exclusive (k:=80) n (by decide) (by decide) v,
    exclusive (k:=48) n (by decide) (by decide) g,
    exclusive (k:=16) n (by decide) (by decide) w⟩

theorem later (m : 149≤n) (q a b c : Bool) (t : Nat) (h : t≤62) :
    detector.eventually (run (input n q a b c) t) ↔ q=true ∧ select a b c=true := by
  constructor
  · rintro ⟨s,u⟩
    rw [←run_add] at u
    exact ((allTimes m q a b c _).mp u).2
  intro u
  refine ⟨68*n+142-t,?_⟩
  rw [←run_add,allTimes m]
  exact ⟨by omega,u⟩

def pivotal (x : Row) (i : Int) :=
  ¬(detector.eventually x ↔ detector.eventually (flip x i))

theorem sensitivity (m : 149≤n) (a b c : Bool) :
    let z := input n true a b c
    let j := origin n
    (pivotal (run z 1) (j+81) ↔ b≠c) ∧
    (pivotal (run z 10) (j+58) ↔ a=false) ∧
    (pivotal (run z 36) (j+52) ↔ a=true) := by
  dsimp only [pivotal]
  obtain ⟨_,u,v,w⟩ := switches n true a b c
  rw [u,v,w]
  simp only [later m _ _ _ _ 1 (by decide),later m _ _ _ _ 10 (by decide),
    later m _ _ _ _ 36 (by decide)]
  cases a <;> cases b <;> cases c <;> decide

end Rule30.HiddenFollow
