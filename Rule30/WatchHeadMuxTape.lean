import Rule30.WatchHeadMuxSwitch

/-!
A fixed 1784-cell background supplies 01 forever. Iterating the
16-tick inverse compiler only changes a finite prefix of this
background. The compiler receives the pairs but no addresses.
-/
namespace Rule30.HeadMux
open Packet Plan.Packed Routing PhaseReader PhaseReader.Memory.Route Strip

private def ring : Nat := 0x6ef3883ad9d88513f9f0290599c237cd3828493be1f85bc703addc019ba2ebb89432dd3a3f42f79d8c9b343065fb788922d44f923aff7f062d607c52ac4dbcbd2c4ed9510f22a1b9328814d2bb75b27379bec2db72746fbf3f47486132ca0d723b9589476a7007c5f177caecfbeeb062d936dd413c3ec79633b393f502e53cd861f944013d219017b0382d93dd9ca42ba17c8cc3a1ff148fa129ed042465142dfb7e0e592c7bbffa0f2b1c2632f079c4389b5a17d17412fe8ec1ca629b88b799c76ed93f05fed346be7ad1d47e70634cb4469779f1123046c1e0c59ecf6bf
private def dock : Nat := 0xadbdd9f5354528744d85b1d323b546388fe66d9e61490fc0f5da81501fb2e7c701cddebf096df139dfa0d5f9f92adf24b19043e744989f8212092dce78a9ac0e017dd7f781ac6722751836bc7681923522d300cb16af14b7aa51a48450002b3ac10bba8d723b28882b24f9fc0f0c14e75359ecf6bf
private def cuts : List Nat := [16,39,52,76,90,95,105,109,117,132,152,158,162,173,183,189]

def ground : Row := fun i =>
  if i < -938 then ring.testBit ((i+938)%1784).toNat
  else dock.testBit (i+938).toNat

def stop (n : Nat) : Int := -1002-1784*n

theorem periodic (i : Int) (hi : i < -938) : ground (i-1784) = ground i := by
  rw [ground,ground,if_pos (by omega),if_pos hi,
    show (i-1784+938)%1784 = (i+938)%1784 by omega]

private def sample := join 1 64 (ring >>> 1720) (join 1 1784 ring dock)

private theorem window : Has ground (-2786) 2794 sample := by
  have a : Has ground (-2786) 64 (ring >>> 1720) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
      show ((-2786+(i:Int)+938)%1784).toNat = 1720+i by omega]
  have b : Has ground (-2722) 1784 ring := by
    intro i hi
    rw [ground,if_pos (by omega),show ((-2722+(i:Int)+938)%1784).toNat=i by omega]
  have c : Has ground (-938) 946 dock := by
    intro i _
    rw [ground,if_neg (by omega),show (-938+(i:Int)+938).toNat=i by omega]
  exact a.append (b.append c)

private theorem early (i : Int) (lo : -2762 ≤ i) (hi : i < 0) :
    front ground 16 (i-24) = ground i := by
  have q := (window.after (m:=2762) 16 (by decide)).replace
    (m:=2762) (b:=sample >>> 24) (by decide) (by decide +kernel)
  have p := q (i+2762).toNat (by omega)
  rw [Nat.testBit_shiftRight,window _ (by omega),
    show -2786+↑(24+(i+2762).toNat)=i by omega,
    show -2786+↑(16:Nat)+↑(i+2762).toNat=i-24+↑(16:Nat) by omega] at p
  exact p.symm

theorem cycle (i : Int) (hi : i < 0) : front ground 16 (i-24) = ground i := by
  have ind (n : Nat) : ∀ j : Int, -n ≤ j → j < 0 → front ground 16 (j-24) = ground j := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro j lo hj
      by_cases e : -2762 ≤ j
      · exact early j e hj
      have old := ih (j+1784) (by omega) (by omega)
      have s := periodic (j+1784) (by omega)
      rw [show j+1784-1784=j by omega] at s
      rw [s,←old]
      let z := atSite ground (-1784)
      have h : front z 16 (j+1784-24) = front ground 16 (j+1784-24) := by
        apply light_cone
        intro k _ upper
        rw [show z k=ground (-1784+k) from rfl,show -1784+k=k-1784 by omega]
        exact periodic k (by omega)
      rw [show z=atSite ground (-1784) from rfl,Connect.local_eq,atSite,
        show -1784+(j+1784-24)=j-24 by omega] at h
      exact h
  exact ind (-i).toNat i (by omega) hi

private theorem segment (n : Nat) : Has ground (stop (n+1)) 1848 sample := by
  induction n with
  | zero => exact fun i hi => window i (by omega)
  | succ n ih =>
    intro i hi
    rw [show stop (n+1+1)+i=stop (n+1)+i-1784 by unfold stop;omega,
      periodic _ (by unfold stop;omega)]
    exact ih i hi

private theorem checked : Sync.test 1848 sample 0 1760 cuts = true := by decide +kernel

theorem reverse {x : Row} {d : Card} {n : Nat}
    (h : Same ((command d).turn x) ground (stop n)) :
    Same x ground (stop (n+1)) := by
  have e : Sync.Strip (Sync.slide ground 16) (Sync.slide ground 16) (Sync.slide x 16)
      (stop (n+1)) (stop n-24) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    have a := cycle (i+24) (by unfold stop at *;omega)
    have b := h (i+24) (by omega)
    rw [Connect.turn_eq,atSite] at b
    rw [show i+24-24=i by omega] at a
    change front x 16 (-24+(i+24))=_ at b
    rw [show -24+(i+24)=i by omega] at b
    exact a.trans b.symm
  rw [show stop n-24 = stop (n+1)+↑(1760:Nat) by unfold stop;omega] at e
  have p := Sync.check checked (segment n) (x:=ground) (y:=x) (l:=stop (n+1)) (by omega) e
  exact fun i hi => (p.same _ (by omega)).symm

def tape : List Card → Row
  | [] => ground
  | d::ds => (command d).load (tape ds)

def seed (p : Bool) (ds : List Card) : Row := fun i =>
  if i < 0 then tape ds i else decide (i=1) && p

def current : List Card → Card
  | [] => .pad
  | d::_ => d

theorem supply {x : Row} {ds : List Card} (h : Same x (tape ds) 0) :
    (command (current ds)).Present x ∧
    Same ((command (current ds)).turn x) (tape ds.tail) 0 := by
  cases ds with
  | nil =>
    have w : Has ground (-24) 24 (dock >>> 914) := by
      intro i hi
      rw [Nat.testBit_shiftRight,ground,if_neg (by omega),
        show (-24+(i:Int)+938).toNat=914+i by omega]
    have c : (command .pad).Present ground :=
      w.replace (by decide) (by decide +kernel)
    have cmd := Op.Present.other c (y:=x) h
    refine ⟨cmd,fun i hi => (shield _ cmd h i hi).trans ?_⟩
    rw [Connect.turn_eq,atSite]
    change front ground 16 (-24+i) = ground i
    rw [show -24+i=i-24 by omega]
    exact cycle i hi
  | cons d ds =>
    obtain ⟨p,q⟩ := Banks.loaded (shield d) (tape ds)
    have cmd := Op.Present.other p (y:=x) h
    exact ⟨cmd,fun i hi => (shield d cmd h i hi).trans (q i hi)⟩

theorem fixed (ds : List Card) : Same (tape ds) ground (stop ds.length) := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    have q := (supply (ds:=d::ds) (x:=tape (d::ds)) (fun _ _ => rfl)).2
    exact reverse (d:=d) (fun i hi => (q i (by unfold stop at hi;omega)).trans (ih i hi))

theorem tails (p : Bool) (ds : List Card) :
    (∀ i : Int, i < stop ds.length →
      seed p ds (i-1784) = seed p ds i ∧ seed p ds i = ground i) ∧
    (∀ i : Int, 1 < i → seed p ds i = false) := by
  constructor
  · intro i hi
    have h : i < -938 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),fixed ds i hi,
      fixed ds (i-1784) (by omega),periodic i h]
    exact ⟨rfl,rfl⟩
  · intro i hi
    simp [seed,show ¬ i<0 by omega,show i≠1 by omega]

end Rule30.HeadMux
