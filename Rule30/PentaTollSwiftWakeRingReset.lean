import Rule30.PentaTollSwiftWakeRingRelay

/-!
Agreement in phase through a nonzero moving column spreads to the
next column as soon as that column carries one. This resets the
unknown eastern cell. It extends the shift caused by a single digit
change all the way to the next zero separator, regardless of the
comparison row to the east of the source.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {x y : Row} {c : State} {s t : Nat} {j : Int}

theorem spread (h : Agree j (ray y t) (ray x (s+t))) (v : ray x (s+t) j=true) :
    Agree (j+1) (ray y (t+1)) (ray x (s+(t+1))) := by
  intro k l
  rw [←Nat.add_assoc,advance,advance,h _ (by omega),h _ (by omega)]
  by_cases r : k=j+1
  · rw [r,show j+1-1=j by omega,v]
    simp [localRule]
  rw [h k (by omega)]

theorem spreadTo (h : Agree j (ray y t) (ray x (s+t))) (u : Nat) (l : t≤u) :
    Agree j (ray y u) (ray x (s+u)) := by
  have a := h.after (u-t)
  rw [←Carrier.add,←Carrier.add,Nat.add_assoc,Nat.add_sub_of_le l] at a
  exact a

theorem cross (a : c.Ready x) (ready : c.tick≤s) (h : ∀ d,Agree c.site (ray y d) (ray x (s+d)))
    {n : Nat} (z : n≤c.len) :
    let t := n*c.width
    Agree (c.site+↑n) (ray y t) (ray x (s+t)) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    let t := n*c.width
    have cut : ZeroReturn.clear c.positive c.word c.len := (result c.positive c.word).safe
    have here := (ZeroReturn.physical (hp:=c.positive) (n:=n) a
      (fun k v => cut k (by omega))).2
    obtain ⟨u,l,v,on⟩ := Word.awake c.positive (cut n z) (s+t)
    have g : ray x u (c.site+↑n)=true := (here u (by unfold t at l;omega)).trans on
    have f : Agree (c.site+↑n) (ray y (u-s)) (ray x (s+(u-s))) :=
      spreadTo (ih (by omega)) (u-s) (by omega)
    have r := spread f (by rwa [Nat.add_sub_of_le (by omega : s≤u)])
    dsimp only
    rw [Int.natCast_succ,←Int.add_assoc,Nat.succ_mul]
    exact spreadTo r _ (by unfold t at v;omega)

theorem sync (a : c.Ready x) (ready : c.tick≤s) (h : ∀ d,Agree c.site (ray y d) (ray x (s+d)))
    (l : c.len*c.width≤t) :
    Agree ((c.next x).site-1) (ray y t) (ray x (s+t)) := by
  have v := spreadTo (cross a ready h (Nat.le_refl c.len)) t l
  rwa [show (c.next x).site-1=c.site+↑c.len by unfold State.next;dsimp;omega]

noncomputable def delay (c : State) := c.len*c.width

theorem Bank.reset (b : Bank x c) (i s : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) (d : Nat) (l : delay (b.cell i)≤d) :
    let j := ((b.cell i).next x).site
    Agree (j-1) (ray y d) (ray x (s+d+gap i)) := by
  rw [show s+d+gap i=s+gap i+d by omega]
  exact sync (b.exact i).1 (by omega) (b.synced i s h a) l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
