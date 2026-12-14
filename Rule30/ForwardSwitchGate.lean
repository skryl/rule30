import Rule30.ForwardSwitchLocal

/-!
The two sweeps are data operations. One of the two writes is followed
by a choice between two higher destinations, the other by a one-bit
readout. At either write the operands and destinations can be changed
arbitrarily. The lower driving prefix suffices to keep the laws.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through flipSite earlier)

variable {b : Block} {x : Tape} {s : Schedule} {l w t u y z : Frame}

theorem Both.stored (h : Both s l w t u y z) :
    let q := l.raw.a
    s.payload w=(!l.data.get q) ∧ w.data.get (!q)=l.data.get (!q) ∧
    u.data=w.data ∧ y.data.get q=w.data.get q ∧
    y.data.get (!q)=(!l.data.get (!q)) := by
  obtain ⟨a,p,_,c,d,_,e,_⟩ := h
  dsimp only
  refine ⟨?_,?_,d,?_,?_⟩
  · rw [Schedule.payload,a,p,(Pair.write _ _).1]
  · rw [p,(Pair.write _ _).2]
  · rw [e,c,d]
    have v := (Pair.write w.data (!l.raw.a)).2
    rwa [Bool.not_not] at v
  · rw [e,c,(Pair.write _ _).1,d,p,(Pair.write _ _).2]

theorem Both.complement (h : Both s l w t u y z) : y.data=l.data.reverse := by
  rw [h.2.2.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.1]
  cases l.raw.a <;> simp [Pair.toggle,Pair.reverse]

theorem Both.results (h : Both s l w t u y z) :
    t.targets=w.targets.toggle ((!l.data.get l.raw.a) ^^ s.swap) ∧
    z.raw.d=(y.raw.d ^^ ((!l.data.get (!l.raw.a)) ^^ s.testSign)) := by
  have p := h.stored
  unfold Both at h
  obtain ⟨_,_,e,c,_,f,_,_,_,j⟩ := h
  rw [e,Schedule.routeTo,p.1,j,f,c,p.2.2.2.2]
  exact ⟨rfl,rfl⟩

theorem Block.undo (b : Block) (x : Tape) {i j : Nat} (h : i≤j) :
    b.view (passes x i) j=b.view x (j-i) := by
  unfold Block.view
  rw [show j=i+(j-i) by omega,steps_add,cancel,Nat.add_sub_cancel_left]

theorem Block.now (b : Block) (x : Tape) (i : Nat) :
    b.view (passes x i) i=frame x b.d := by
  rw [Block.view,cancel]

theorem Active.reenter (h : Active b) {i : Nat}
    (e : Through x (steps b.base i) b.d) : b.localRun (passes x i) :=
  h.localRun (lift (s:=b.slot) (x:=b.base) (z:=b.base) (fun _ _ => rfl) e)

theorem Active.address (h : Active b) (e : Through x (steps b.base b.start) b.d) :
    (b.view x (b.first-b.start)).data=(frame x b.d).data.toggle (x (b.d+1)) := by
  have r := (h.reenter e).2.1
  rw [b.now,b.undo _ (Nat.le_of_lt h.order.1)] at r
  exact r

theorem Active.route (h : Active b) (e : Through x (steps b.base b.first) b.d) :
    (b.view x (b.route-b.first)).targets=
      (frame x b.d).targets.toggle (b.scheme.routeTo (frame x b.d)) := by
  have r := (h.reenter e).2.2.1
  rw [b.now,b.undo _ (Nat.le_of_lt h.order.2.1)] at r
  exact r

theorem Active.second_load (h : Active b) (e : Through x (steps b.base b.first) b.d) :
    let v := b.view x (b.reload-b.first)
    v.data=(frame x b.d).data ∧ b.scheme.next v=(!b.scheme.first (frame x b.d)) := by
  have r := h.reenter e
  have a := r.2.2.2.2.1
  have c := r.2.2.2.1.trans (congrArg (!·) r.1.symm)
  have := h.order
  rw [b.now,b.undo _ (by omega)] at a c
  exact ⟨a,c⟩

theorem Active.other (h : Active b) (e : Through x (steps b.base b.reload) b.d) :
    (b.view x (b.second-b.reload)).data=(frame x b.d).data.toggle
      (b.scheme.next (frame x b.d)) := by
  have r := (h.reenter e).2.2.2.2.2.2.1
  have := h.order
  rw [b.now,b.undo _ (by omega)] at r
  exact r

theorem Active.response (h : Active b) (e : Through x (steps b.base b.second) b.d) :
    let v := frame x b.d
    let p := b.view x (b.test-b.second)
    p.raw.b=v.raw.b ∧ p.raw.d=(v.raw.d ^^ (v.data.get (b.scheme.other v) ^^ b.scheme.testSign)) := by
  have r := (h.reenter e).2.2.2.2.2.2.2.2
  have := h.order
  rw [b.now,b.undo _ (by omega)] at r
  exact r

def site (b : Block) (q : Bool) := if q then b.d+2 else b.d+3

theorem flip (b : Block) (x : Tape) (q : Bool) :
    let v := frame x b.d
    let u := frame (flipSite x (site b q)) b.d
    u.raw.a=v.raw.a ∧ u.data.get q=(!v.data.get q) ∧
    u.data.get (!q)=v.data.get (!q) ∧ u.targets=v.targets := by
  cases q <;> simp [site,frame,cells,Frame.data,Frame.targets,Pair.get,flipSite]

theorem edited (b : Block) (x : Tape) {i : Nat} (e : Through x (steps b.base i) b.d)
    (q : Bool) : Through (flipSite x (site b q)) (steps b.base i) b.d := by
  intro j a
  have k : b.d<site b q := by unfold site;split <;> omega
  exact (earlier _ k _ a).trans (e j a)

theorem Active.single (h : Active b) (e : Through x (steps b.base b.first) b.d) :
    let v := frame x b.d
    let f := fun q => (b.view (flipSite x (site b q)) (b.route-b.first)).targets
    f (b.scheme.first v)=((b.view x (b.route-b.first)).targets).reverse ∧
    f (!b.scheme.first v)=(b.view x (b.route-b.first)).targets := by
  let v := frame x b.d
  let q := b.scheme.first v
  let z := frame (flipSite x (site b q)) b.d
  let w := frame (flipSite x (site b (!q))) b.d
  have ⟨a,p,_,r⟩ := flip b x q
  have ⟨j,_,k,l⟩ := flip b x (!q)
  rw [Bool.not_not] at k
  have c : b.scheme.first z=q := congrArg (· ^^ b.scheme.firstSign) a
  have d : b.scheme.first w=q := congrArg (· ^^ b.scheme.firstSign) j
  dsimp only
  rw [h.route (edited b x e q),h.route (edited b x e (!q)),h.route e,
      r,l,Schedule.routeTo,Schedule.routeTo,Schedule.routeTo,
      Schedule.payload,Schedule.payload,Schedule.payload,c,d,p,k,
      Bool.not_xor,Pair.opposite]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardSwitch
