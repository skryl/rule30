import Rule30.ForwardWallEdit

/-!
The second pair as persistent data. In mode zero one of U and V
changes over two sweeps, selected by the value just written to Y.
In mode one a comparison between the unchanged Y and the written Z
controls a change to V. Each program uses the phase with hand zero.
-/
namespace Rule30.ForwardWall
open RingScan

theorem low (p : Data) :
    let s : State := ⟨false,false,p⟩
    s.next.next=⟨false,false,!p.y,!p.z,p.u ^^ s.next.p.y,p.v ^^ !s.next.p.y⟩ ∧
    s.next.swapLast.next.p.u=(!s.next.next.p.u) ∧
    s.next.swapLast.next.p.v=(s.next.next.p.v ^^ !s.next.p.u) := by
  rcases p with ⟨y,z,u,v⟩
  cases y <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem high (p : Data) :
    let s : State := ⟨true,false,p⟩
    s.next.next=⟨true,false,!p.y,!p.z,p.u,p.v ^^ (p.y == s.next.p.z)⟩ ∧
    s.next.swapLast.next.p.u=p.u ∧
    s.next.swapLast.next.p.v=(s.next.next.p.v ^^ p.y) := by
  rcases p with ⟨y,z,u,v⟩
  cases y <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem State.clean (s : State) :
    s.hand=false ∨ s.next.hand=false := by
  rcases s with ⟨m,a,p⟩
  cases a <;> simp [next]

theorem State.live (s : State) :
    s.next.next.mode=s.mode ∧ s.next.next.hand=s.hand ∧
    s.next.next.next.p.y=(!s.next.p.y) ∧ s.next.next.next.p.z=(!s.next.p.z) := by
  refine ⟨rfl,?_,s.next.twice⟩
  simp [next]

theorem State.paired (s : State) (e : s.hand=false) :
    s.next.next=⟨s.mode,false,!s.p.y,!s.p.z,
      if s.mode then s.p.u else s.p.u ^^ s.next.p.y,
      s.p.v ^^ (if s.mode then s.p.y == s.next.p.z else !s.next.p.y)⟩ := by
  rcases s with ⟨m,a,p⟩
  change a=false at e
  subst a
  cases m
  · exact (low p).1
  exact (high p).1

variable {x : Tape} {r n : Nat} {b : Slot}

theorem Active.second (a : Active x r n b) :
    strip (steps x (visit r (n+2) b)) b.base=(memory x r n b).next.next.word := by
  rw [(a.older.older).read,a.older.next,a.next]

/-- The pair read before either operation and after both. Y and Z
may take arbitrary values, independent of the second pair. -/
theorem Active.relay (a : Active x r n b) (e : (memory x r n b).hand=false) :
    let s := memory x r n b
    let before := (strip (steps x (visit r n b)) b.base).p
    let written := (strip (steps x (visit r n b+8)) b.base).p
    let after := (strip (steps x (visit r (n+2) b)) b.base).p
    after.y=(!before.y) ∧ after.z=(!before.z) ∧
    after.u=(if s.mode then before.u else before.u ^^ written.y) ∧
    after.v=(before.v ^^ (if s.mode then before.y == written.z else !written.y)) := by
  dsimp only
  rw [a.read,a.write,a.second,State.paired _ e]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Change just the freshly written target after the first operation.
The response at the persistent pair can involve both cells. -/
theorem Active.relay_edit (a : Active x r n b) (e : (memory x r n b).hand=false) :
    let s := memory x r n b
    let y := flipSite (steps x (visit r n b+8)) (target b.base s.address)
    let after := (strip (steps x (visit r (n+2) b)) b.base).p
    let changed := (strip (steps y (gap r n+elapsed r (n+1) 1)) b.base).p
    changed.u=(after.u ^^ !s.mode) ∧
    changed.v=(after.v ^^ (if s.mode then s.p.y else !s.next.p.u)) := by
  dsimp only
  rw [a.second,a.changed.2.2]
  generalize memory x r n b=s at *
  rcases s with ⟨m,a₀,p⟩
  change a₀=false at e
  subst a₀
  cases m
  · have h := (low p).2
    simp only [State.advance,State.word,Bool.not_false,Bool.xor_true,Bool.false_eq_true,if_false]
    exact h
  have h := high p
  refine ⟨?_,h.2.2⟩
  simp only [State.advance,State.word,Bool.not_true,Bool.xor_false,h.1]
  exact h.2.1

end Rule30.ForwardWall
