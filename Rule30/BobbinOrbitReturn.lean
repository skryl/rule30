import Rule30.BobbinOrbitRays

/-!
At arbitrarily late returns, the active block is available together
with as many distinct generated Y words as requested. The Y words
are on their actual rays. They form a sparse subset of the live
queue, whose whole width is given by the source formula.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 380000

theorem initialControl (k : Nat) (b : Bool) : first (branchRow k b)=switch b := by
  have t : branchRow k b 2571=b := by rw [branchRow,Hub.replace,if_pos rfl]
  have z : first (contactRow k)=X := by
    have a := (held k).round.ring
    have w (j : Nat) (l : j<29) :
        contactRow k (2550+↑j)=(shell (Ring.code (items 0))).testBit j :=
      by
      have h := (a.word j (by
        have : 29≤HiddenTile.Holly.Home.Four.span (Ring.code (items 0)) := by decide
        omega)).symm
      rw [Int.zero_add] at h
      rw [contactRow,shift]
      exact h
    unfold first
    rw [show (2559:Int)=2550+↑(9:Nat) by decide,w _ (by decide),
      show (2560:Int)=2550+↑(10:Nat) by decide,w _ (by decide),
      show (2564:Int)=2550+↑(14:Nat) by decide,w _ (by decide),
      show (2565:Int)=2550+↑(15:Nat) by decide,w _ (by decide),
      pinLow k]
    rfl
  cases b
  · rw [unchanged];exact z
  have a (j : Int) (h : j≠2571) : branchRow k true j=contactRow k j :=
    Decidable.byContradiction fun e => h ((toggled k j).mp e)
  unfold first at z ⊢
  rw [a 2559 (by decide),a 2560 (by decide),a 2564 (by decide),a 2565 (by decide),t]
  simp only [X,List.cons.injEq] at z
  rw [z.1,z.2.1,z.2.2.1,z.2.2.2.1]
  rfl

theorem carried (k : Nat) (b : Bool) {i : Nat} (lt : i<k) (go : reaches i (visit k)) :
    let j := address i (visit k)
    block (branchRow k b) j=Y ∧ ∀ l : Int, j≤l → row false l=false := by
  have eastEnd := east lt
  refine ⟨?_,fun _ l => blank false _ (by omega)⟩
  have h := shown go
  change block (contactRow k) (address i (visit k))=Y at h
  let j := address i (visit k)
  have g (u : Int) (lo : 2426≤u) :
      view (branchRow k b) (j-2426) u=view (contactRow k) (j-2426) u := by
    rw [view,view,branchRow,Hub.replace,if_neg (by unfold j;omega)]
  change block (branchRow k b) j=Y
  rw [block,printout,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide),
    g _ (by decide)]
  exact h

theorem simultaneous (n limit : Nat) :
    ∃ k, limit<k ∧
      ∀ i<n, serial i<k ∧
        (∀ b, block (branchRow k b) (address (serial i) (visit k))=Y) ∧
        ∀ j : Int, address (serial i) (visit k)≤j → row false j=false := by
  obtain ⟨k,l,h,g⟩ := later (serial n) limit
  refine ⟨k,l,?_⟩
  intro i lt
  have u := Nat.lt_trans (ordered lt) h
  have f := prior (Nat.le_of_lt lt) g
  exact ⟨u,fun b => (carried k b u f).1,(carried k false u f).2⟩

theorem repeated (i limit : Nat) :
    ∃ k, limit<k ∧ i<k ∧ block (contactRow k) (address i (visit k))=Y := by
  obtain ⟨k,l,h,g⟩ := later i limit
  exact ⟨k,l,h,shown g⟩

theorem trip (r : Nat) (b : Bool) :
    let z := branchRow r b
    let w := seed r b
    first z=switch b ∧ glyph (run z 301)=switch b ∧ run z 1404 1918=b ∧
    At w (4+5*r+4) 3 (b::bank r P) ∧
    line source w (4+stride r)=bank r P++(if b then [false] else []) ∧
    ((∃ t,line source w t=[]) ↔ detector.eventually z) := by
  obtain ⟨u,v,w⟩ := response r b
  obtain ⟨h,l⟩ := branch r b (start r b)
  refine ⟨initialControl r b,u,v,h,l,?_⟩
  constructor
  · rintro ⟨t,q⟩
    exact ⟨76027,(w _).mpr ⟨((decision _ _ _).mp q).1,0,rfl⟩⟩
  rintro ⟨t,q⟩
  exact ⟨_,(decision _ _ _).mpr ⟨((w _).mp q).1,Nat.le_refl _⟩⟩

end Rule30.ForwardLoom.Bobbin.Orbit
