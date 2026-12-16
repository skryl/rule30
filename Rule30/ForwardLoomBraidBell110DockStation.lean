import Rule30.ForwardLoomBraidBell110DockGate

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Gate
open Rule30.Packet (Has agree)
open Pulse110 (Phase stored)
open Routing.Op (LeftEq readied)

variable {x : Row} {a b c e d : Bool}

theorem returnGate (h : Raw x d) : Loaded (run x 69919) false false d d := by
  refine ⟨h.restored.1.trans Bell110Dock.control,?_⟩
  have p : packet false false d d=stored (pick d).data := by cases d <;> rfl
  rw [p]
  exact h.restored.2

theorem Loaded.next (h : Loaded x a b c e) :
    Loaded (run x period) false false (value a b c e) (value a b c e) := by
  have g := returnGate h.write
  rwa [←run_add] at g

theorem Loaded.raw (h : Loaded x a b c e) (k : Nat) :
    Raw (run x (period*k+17)) (value a b c e) := by
  have z := h.write.forever k
  rwa [←run_add,Nat.add_comm] at z

theorem Loaded.back (h : Loaded x a b c e) (k : Nat) :
    Loaded (run x (period*(k+1))) false false (value a b c e) (value a b c e) := by
  have g := returnGate (h.raw k)
  rw [←run_add] at g
  rwa [show period*(k+1)=period*k+17+69919 by unfold period;omega]

theorem Loaded.early (h : Loaded x a b c e) {t : Nat} (l : t<17) : ¬mark x t := by
  let y := board true (fun _ => false)
  have u : Raw y true := starts true _
  have v := returnGate u
  intro p
  have b : mark y (69919+t) := by
    intro i
    have g : run (run y 69919) (t+i.val) sensor=run x (t+i.val) sensor := by
      apply light_cone
      intro j _ r
      have q : j<0 := by unfold sensor at r;omega
      exact (v.1 _ q).trans (h.1 _ q).symm
    rw [←run_add,←Nat.add_assoc] at g
    exact g.trans (p i)
  exact Bool.noConfusion ((Cert.vertical u _).mp b).2

theorem Loaded.vertical (h : Loaded x a b c e) (t : Nat) :
    mark x t ↔ t%69936=1338 ∧ value a b c e=false := by
  by_cases l : t<17
  · exact iff_of_false (h.early l) (by omega)
  have q : mark x t ↔ mark (run x 17) (t-17) := by
    apply forall_congr'
    intro j
    change run x (t+j.val) sensor=_ ↔ run (run x _) (t-17+j.val) sensor=_
    rw [←run_add,show 17+(t-17+j.val)=t+j.val by omega]
  rw [q,Cert.vertical h.write]
  have p : (t-17)%69936=1321 ↔ t%69936=1338 := by omega
  rw [p]

theorem Loaded.spatial (h : Loaded x a b c e) (t : Nat) :
    Cert.detector.fires (run x t) ↔ t%69936=1338 ∧ value a b c e=false := by
  by_cases l : t<17
  · exact iff_of_false (fun u => h.early l (Cert.implies u)) (by omega)
  have q := (Cert.spatial h.write (t-17)).trans (Cert.vertical h.write _)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at q
  rw [q,show (t-17)%69936=1321 ↔ t%69936=1338 by omega]

def seed (a b c e : Bool) (east : Row) : Row := fun i =>
  if i<0 then program i else if i<8 then (packet a b c e).testBit i.toNat else east i

theorem initial (a b c e : Bool) (east : Row) : Loaded (seed a b c e east) a b c e := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i g
  simp [seed,show ¬((i:Int)<0) by omega,show (i:Int)<8 by omega]

theorem west :
    ∃p r : Nat,0<r ∧ ∀a b c e east,∀i : Int,i≤ -1-↑p →
      seed a b c e east (i-r)=seed a b c e east i := by
  have v := (initial true false true true (fun _ => false)).next
  let x := seed true false true true (fun _ => false)
  have z (i : Int) (l : i≤ -1-69936) :
      Diagonal.Packets.Ground.right x 69936 i=Diagonal.Packets.Ground.right x 0 (i+69936) := by
    have a := v.1 (i+69936) (by omega)
    have b : LeftEq x program := (initial _ _ _ _ _).1
    rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,
      show i+69936+↑(0:Nat)=i+69936 by omega]
    exact a.trans (b (i+69936) (by omega)).symm
  have g := Diagonal.Packets.Spatial.determines (d:=69936) (by decide)
    (t:=69936) (s:=0) (by decide) z
  obtain ⟨p,r,l,_,w⟩ := g.repeats
  refine ⟨69936+p,r,l,?_⟩
  intro a b c e east i k
  have u := w i (by omega)
  unfold x at u
  rw [seed,seed,if_pos (by omega),if_pos (by omega)] at u ⊢
  exact u

end Rule30.ForwardLoom.Braid.Bell110Dock.Gate
