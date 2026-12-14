import Rule30.TritSilence
namespace Rule30.TritLatch
open Packet Plan.Packed

variable {x : Row} {j : Int} {a b n k r d i : Nat}
variable {s : Fin 3} {w : Nat → Fin 3}

private theorem left1 : ∀ a : Fin 3, agree 326 (trit.command a) (triple a 0 0)=true := by
  decide +kernel
private theorem left2 : ∀ a b : Fin 3,
    agree 652 (trit.prepend a (trit.command b)) (triple a b 0)=true := by
  decide +kernel

private theorem at_offset (j : Int) (k : Nat) :
    trit.start j k=j-326*((k:Int)+1) := by rfl

private theorem next_offset (j : Int) (k : Nat) :
    trit.start j (k+1)+(↑(326:Nat):Int)=trit.start j k := by
  rw [at_offset,at_offset]
  omega

/-- The quiet region depends on command cells only. It does not need a
register at the head of the stream yet. -/
def Material (x : Row) (j : Int) (w : Nat → Fin 3) :=
  ∀ k, Has x (trit.start j k) 326 (trit.command (w k))

theorem Material.two (h : Material x j w) (k : Nat) :
    Has x (trit.start j (k+1)) 652 (trit.prepend (w (k+1)) (trit.command (w k))) :=
  (h (k+1)).append (b:=trit.command (w k)) (m:=trit.width)
    (by rw [next_offset];exact h k)

private theorem strip (h : Material x j w) (k : Nat) :
    ∃ a b c : Fin 3,
      Has x (trit.start j k) (min (326*(k+1)) 978) (triple a b c) := by
  match k with
  | 0 => exact ⟨_,_,_,(h 0).replace (by decide) (left1 _)⟩
  | 1 => exact ⟨_,_,_,(h.two 0).replace (by decide) (left2 _ _)⟩
  | k+2 =>
    rw [Nat.min_eq_right (by omega)]
    exact ⟨_,_,_,(h (k+2)).append
      (b:=trit.prepend (w (k+1)) (trit.command (w k))) (m:=652)
      (by rw [next_offset];exact h.two k)⟩

theorem Material.quiet (h : Material x j w) (far : 221≤j) (ht : r<216) :
    Clear (run x r) (-6) := by
  let k := (j+5+r).toNat/326
  obtain ⟨a,b,c,u⟩ := strip h k
  let i := (-6-(r:Int)-trit.start j k).toNat
  refine clear_triple (i:=i) u ht ?_ ?_ ?_
  all_goals unfold i k; rw [at_offset]; omega

theorem quiet_material (h : trit.Ready x j s w) (far : 221≤j) (ht : r<216) :
    Clear (run x r) (-6) := Material.quiet h.tape far ht

def Crossing (x : Row) (d t : Nat) :=
  Edge x (1-d) t ∧ (2≤d → d≠3 → Clear x (1-d))

def Approaches (x : Row) (d : Nat) :=
  ∀ t<d, Crossing (run x t) (d-t) t

def origin (m : Nat) : Int := 1+110*(m:Int)

private theorem now (m : Nat) (h : trit.Ready x (origin (m+1)) s w) (ht : r<216) :
    Crossing (run x r) (216*(m+1)-r) r := by
  cases m with
  | zero =>
    have p := (h.tape 0).append (m:=16) (b:=trit.state s) (by
      rw [at_offset,show trit.width=326 by rfl]
      exact h.reg)
    have u := last_packet (c:=w 0) (s:=s) p ht
    rw [Last,show 216-(216-r)=r by omega] at u
    exact u
  | succ m =>
    have v := earlier (c:=w (m+1)) (s:=w m) (Material.two h.tape m) ht
    rw [at_offset,origin,
      show 1+110*((↑(m+1+1:Nat)):Int)-326*((↑(m+1:Nat):Int)+1)+r =
        1-↑(216*(m+1+1)-r:Nat) by omega] at v
    refine ⟨v,?_⟩
    intro _ _ y eq hit
    exact quiet_material h (by unfold origin;omega) ht y
      (fun i hi => eq i (by omega)) hit

theorem approaches (m : Nat) (h : trit.Ready x (origin m) s w) :
    Approaches x (216*m) := by
  induction m generalizing x s w with
  | zero => intro t ht;omega
  | succ m ih =>
    intro t ht
    by_cases lt : t<216
    · exact now m h lt
    have v := h.next trit_valid
    rw [show trit.ticks=216 by rfl,show trit.width=326 by rfl,
      show origin (m+1)+(↑(216:Nat):Int)-↑(326:Nat)=origin m by unfold origin;omega] at v
    have u := ih v (t-216) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega : 216≤t),
      show 216*m-(t-216)=216*(m+1)-t by omega] at u
    unfold Crossing Edge phasePair at *
    rw [show (t-216)%12=t%12 by omega] at u
    exact u

theorem destination (m : Nat) (h : trit.Ready x (origin m) s w) :
    Has (run x (216*m)) 1 16 (trit.state (trit.advance s w m)) := by
  have p := (h.run trit_valid m).reg
  rw [Packet.Machine.position,origin,show trit.ticks=216 by rfl,
    show trit.width=326 by rfl] at p
  have e : (1+110*(m:Int))+(m:Int)*((↑(216:Nat):Int)-↑(326:Nat))=1 := by
    rw [show ((↑(216:Nat):Int)-↑(326:Nat))= -110 by decide]
    omega
  rw [e] at p
  exact p

end Rule30.TritLatch
