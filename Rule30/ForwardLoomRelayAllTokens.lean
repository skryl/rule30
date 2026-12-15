import Rule30.ForwardLoomRelayAllSource

/-! At slots zero and one the only safe tokens are T and U
respectively. Both append themselves and exchange the slots. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Command applyTo)

def slot (q : Bool) : Phase := if q then 1 else 0
def tag (q : Bool) : State := if q then .third else .second

def turn : State → Bool → State
  | .second, false => .third
  | .third, true => .second
  | _, _ => .first

def value (q : Bool) (w : Word) := w.foldl turn (tag q)
def atEnd (s : State) := slot (decide (s=.third))

theorem hold (w : Word) : w.foldl turn .first=.first := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem paired (q : Bool) (w : Word) : value q (q::w)=value (!q) w := by
  cases q <;> rfl

theorem wrong (q : Bool) (w : Word) : value q ((!q)::w)=.first := by
  cases q <;> exact hold w

theorem step (q b : Bool) (z : Word) :
    Reach (slot q) (token b++z) ↔ b≠q ∨ Reach (slot (!q)) (z++token b) := by
  rw [single]
  cases q <;> cases b <;> simp [slot] <;> rfl

theorem scan (q : Bool) (w z : Word) :
    Reach (slot q) (unpack w++z) ↔
      value q w=.first ∨ Reach (atEnd (value q w)) (z++unpack w) := by
  induction w generalizing q z with
  | nil => cases q <;> simp [value,tag,unpack,atEnd,slot]
  | cons b w ih =>
    rw [show unpack (b::w)=token b++unpack w from rfl,List.append_assoc,step]
    by_cases a : b=q
    · subst b
      rw [List.append_assoc,ih,paired,List.append_assoc]
      simp
    rw [show b=(!q) by cases b <;> cases q <;> simp_all,wrong]
    simp

theorem structureZero (w : Word) (e : value false w=.second) :
    ∃ n, unpack w=Relay.copies n := by
  match w with
  | [] => exact ⟨0,rfl⟩
  | true::w =>
    rw [show value false (true::w)=.first from wrong false w] at e
    contradiction
  | [false] => cases e
  | false::false::w =>
    change w.foldl turn .first=.second at e
    rw [hold] at e
    contradiction
  | false::true::w =>
    obtain ⟨n,p⟩ := structureZero w e
    refine ⟨n+1,?_⟩
    change Relay.block true++unpack w=_
    rw [p]
    rfl

theorem quietZero (w : Word) (h : value false w=.second) : ¬Reach 0 (unpack w) := by
  obtain ⟨n,a⟩ := structureZero w h
  rw [a]
  cases n with
  | zero => exact empty _
  | succ n =>
    rintro ⟨k,e⟩
    exact (Relay.live n k).2 e

theorem quiet (q : Bool) (w : Word) (e : value q w=tag q) : ¬Reach (slot q) (unpack w) := by
  cases q
  · exact quietZero w e
  cases w with
  | nil => exact empty _
  | cons b w =>
    cases b
    · rw [show value true (false::w)=.first from wrong true w] at e
      contradiction
    rw [show unpack (true::w)=token true++unpack w from rfl,step]
    have h : value false (w++[true])=.second := by
      rw [value,List.foldl_append]
      change (value false w |> fun s => turn s true)=_
      change value false w=.third at e
      rw [e];rfl
    have a := quietZero _ h
    rw [show unpack (w++[true])=unpack w++token true by simp [unpack]] at a
    exact fun f => a (f.resolve_left (by simp))

theorem mismatch (q : Bool) (w : Word) (e : value q w=tag (!q)) :
    Reach (slot (!q)) (unpack w) := by
  cases w with
  | nil => cases q <;> cases e
  | cons b w =>
    rw [show unpack (b::w)=token b++unpack w from rfl,step]
    left
    intro h
    rw [h,wrong] at e
    cases q <;> cases e

theorem criterion (q : Bool) (w : Word) :
    Reach (slot q) (unpack w) ↔ value q w≠tag q := by
  constructor
  · exact fun h e => quiet _ _ e h
  intro e
  have a := scan q w []
  rw [List.append_nil,List.nil_append] at a
  apply a.mpr
  by_cases b : value q w=.first
  · exact Or.inl b
  have f : value q w=tag (!q) := by
    cases y : value q w <;> cases q <;> simp_all [tag]
  right
  rw [f,show atEnd (tag (!q))=slot (!q) by cases q <;> rfl]
  exact mismatch q w f

theorem startTwo (q : Bool) (w : Word) :
    Reach 2 (unpack (q::w)) ↔ value q w≠tag (!q) := by
  rw [show unpack (q::w)=token q++unpack w from rfl,single]
  have a : Reach (slot q) (unpack w++token (!q)) ↔ value q w≠tag (!q) := by
    rw [←show unpack (w++[!q])=unpack w++token (!q) by simp [unpack],criterion,value,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    change turn (value q w) (!q)≠tag q ↔ _
    cases q <;> cases value _ w <;> decide
  rw [←a]
  cases q <;> simp [slot] <;> rfl

end Rule30.ForwardLoom.RelayAll
