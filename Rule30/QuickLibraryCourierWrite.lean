import Rule30.QuickLibraryCourierScript

/-!
Interpret the four dates on ordinary rows. The high signal determines
the address. The scratch bit at the write takes the chosen record by
XOR at the read. The last date restores the two records in place.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

def atDate (x : Row) (r : Int) (u : Nat) := Seal.read (moving x u) r

def Performs (x : Row) (r : Int) (a : Script) (b : Bool) :=
  Implements a b (atDate x r a.beginAt) (atDate x r a.writeAt)
    (atDate x r a.readAt) (atDate x r a.closeAt)

variable {x y : Row} {r j : Int} {t : Nat} {q b : Bool} {d : Distance}

theorem WideDrive.copy (h : WideDrive x r t j q b) (a : Upper r y x) : WideDrive y r t j q b := by
  obtain ⟨z,w,e⟩ := h
  exact ⟨z,w,fun i hi => (a i hi).trans (e i hi)⟩

theorem WideDrive.drive (h : WideDrive x r t j q b) : Drive x r t j q b := by
  obtain ⟨z,w,e⟩ := h
  exact ⟨z,w.toReady,e⟩

private theorem whole (h : WideDrive x r t j q b) (e : r=j-↑d.val) :
    ∃ u : Fin 8, Has x (r-2) 323 (scene d q b u.val) := by
  let f := fun i : Nat => x (r-2+↑i)
  have small : pack f 3<8 := pack_lt _ _
  have a : Has x (r-2) 3 (pack f 3) := by
    intro i hi
    simp [pack_bit,hi,f]
  obtain ⟨v,g,z⟩ := h
  refine ⟨⟨_,small⟩,a.append (m:=320) ?_⟩
  intro i hi
  rw [Nat.testBit_shiftRight,g.frame _ (by omega),z _ (by omega),
    show j-16+↑(17-d.val+i:Nat)=r-2+↑(3:Nat)+↑i by omega]

private theorem view {z : Nat} (h : Has x (r-2) 323 z)
    (k : Nat) (le : k≤160) : sample z k=atDate x r k := by
  have a := h.after (m:=3) k (by omega)
  unfold sample atDate Seal.read
  dsimp only
  rw [a 2 (by decide),a 1 (by decide),a 0 (by decide),moving,
    show r-2+↑k+↑(2:Nat)=r+↑k by omega,show r-2+↑k+↑(1:Nat)=r-1+↑k by omega,
    show r-2+↑k+↑(0:Nat)=r-2+↑k by omega]
  rfl

theorem WideDrive.perform (h : WideDrive x r t j q b) (e : r=j-↑d.val) :
    Performs x r (script d q) b := by
  obtain ⟨u,v⟩ := whole h e
  have z := exhaust d q b u
  have f := chronology d q
  dsimp only at f z
  rw [view v _ (by omega),view v _ (by omega),view v _ (by omega),view v _ (by omega)] at z
  exact z

/-- These equations hold even with arbitrary new data at the write.
    They do not require a preceding load of those values. -/
theorem WideDrive.after (h : WideDrive x r t j q b) (e : r=j-↑d.val)
    (a : Upper r y (moving x (script d q).writeAt)) :
    let p := script d q
    let w := Seal.read y r
    let k := b ^^ p.invert
    let z := atDate y r (p.closeAt-p.writeAt)
    (atDate y r (p.readAt-p.writeAt)).2.2=(w.2.2 ^^ record k w ^^ p.sign) ∧
    z.1=(w.1 ^^ k) ∧ z.2.1=(w.2.1 ^^ (!k)) := by
  obtain ⟨v,a,g⟩ := Seal.lift a
  have u := (h.copy a).perform e
  have f := chronology d q
  dsimp only at f
  have j : ∀ k, atDate y r k=atDate v r ((script d q).writeAt+k) := g
  have base : Seal.read y r=atDate v r (script d q).writeAt := by
    simpa [atDate] using j 0
  unfold Performs Implements at u
  dsimp only at u ⊢
  rw [j,j,base,Nat.add_sub_of_le (show (script d q).writeAt≤(script d q).readAt by omega),
    Nat.add_sub_of_le (show (script d q).writeAt≤(script d q).closeAt by omega)]
  rw [u.2.2.2.1,u.2.2.2.2]
  exact ⟨u.2.2.1,by rw [u.1]; simp,by rw [u.2.1]; simp⟩

def side (r : Int) (a : Bool) := if a then r else r-1

private theorem selected (x : Row) (r : Int) (k a : Bool) :
    let w := Seal.read (Seal.edit x (side r a)) r
    w.2.2=(Seal.read x r).2.2 ∧ record k w=(record k (Seal.read x r) ^^ (a == k)) := by
  cases k <;> cases a <;>
    simp [record,Seal.read,Seal.edit,side,show r-2≠r by omega,show r-2≠r-1 by omega,
      show r≠r-1 by omega,show r-1≠r by omega]

theorem WideDrive.sensitivity (h : WideDrive x r t j q b) (e : r=j-↑d.val) (a : Bool) :
    let p := script d q
    let w := moving x p.writeAt
    let y := Seal.edit w (side r a)
    (atDate y r (p.readAt-p.writeAt)).2.2=
      ((atDate x r p.readAt).2.2 ^^ (a == (b ^^ p.invert))) := by
  intro p w y
  have high : Upper r y w := by
    intro i hi
    rw [show y=Seal.edit w (side r a) by rfl,Seal.edit,if_neg (by unfold side; split <;> omega)]
  have a₁ := (h.after e high).1
  have a₂ := (h.perform e).2.2.1
  change _=((Seal.read w r).2.2 ^^ record (b ^^ p.invert) (Seal.read w r) ^^ p.sign) at a₂
  have k := selected w r (b ^^ p.invert) a
  change (Seal.read y r).2.2=_ ∧ record _ (Seal.read y r)=_ at k
  rw [a₁,a₂,k.1,k.2]
  have eq (v h e f : Bool) : (v ^^ (h ^^ f) ^^ e)=((v ^^ h ^^ e) ^^ f) := by decide +revert
  exact eq _ _ _ _

end Rule30.Quick.Seven.Library.Courier
