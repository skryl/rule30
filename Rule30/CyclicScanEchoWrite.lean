import Rule30.CyclicScanEchoBase

/-! The occupied high slot prints 11 on two consecutive ticks.
On the very next tick it has become a four-bit output at the same
moving address. A low slot emits 00 on its own later crossing. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

def Blank (x : Row) (j : Int) :=
  x j=false ∧ x (j+1)=true ∧ x (j+2)=true ∧ x (j+3)=false ∧
  x (j-935)=false ∧ x (j-935+1)=true ∧ x (j-935+2)=false

def High (x : Row) (j : Int) (a : Bool) :=
  x j=a ∧ x (j+1)=true ∧ x (j+2)=false ∧ x (j+3)=a
def Low (x : Row) (j : Int) (b : Bool) :=
  x j=false ∧ x (j+1)=false ∧ x (j+2)=b
def Data (x : Row) (j : Int) (p : Pair) :=
  High x j p.1 ∧ Low x (j-935) p.2

def Copy (x : Row) (j : Int) (a : Bool) :=
  x j=a ∧ x (j+1)=a ∧ x (j+2)=false ∧ x (j+3)=false ∧
    (a=true → x (j-3)=false ∧ x (j-2)=false ∧ x (j-1)=true)

private theorem old (a : Bool) :
    (stamp a 0).testBit 277=false ∧ (stamp a 0).testBit 278=true ∧
    (stamp a 0).testBit 279=true ∧ (stamp a 0).testBit 280=false ∧
    (stamp a 0).testBit 170=false ∧ (stamp a 0).testBit 171=true ∧
    (stamp a 0).testBit 172=false := by cases a <;> decide +kernel

private theorem generated (a : Bool) :
    (stamp a 10).testBit 250=a ∧ (stamp a 10).testBit 251=true ∧
    (stamp a 10).testBit 252=false ∧ (stamp a 10).testBit 253=a ∧
    (stamp a 10).testBit 143=false ∧ (stamp a 10).testBit 144=false ∧
    (stamp a 10).testBit 145=a ∧ (stamp a 11).testBit 249=a ∧
    (stamp a 15).testBit 138=false := by cases a <;> decide +kernel

private theorem after (a : Bool) :
    (stamp a 12).testBit 250=a ∧ (stamp a 12).testBit 251=a ∧
    (stamp a 12).testBit 252=false ∧ (stamp a 12).testBit 253=false ∧
    (a=true → (stamp a 12).testBit 247=false ∧ (stamp a 12).testBit 248=false ∧
      (stamp a 12).testBit 249=true) := by cases a <;> decide +kernel

variable {y : Motion} {j : Int} {s : Nat} {p : Pair}

theorem Record.old (h : Record y j s p) : Blank (y 0) (j+27) := by
  obtain ⟨a,b⟩ := h 0 0 (by omega) rfl
  obtain ⟨c0,c1,c2,c3,_⟩ := Echo.old p.1
  obtain ⟨_,_,_,_,e0,e1,e2⟩ := Echo.old p.2
  exact ⟨Eq.trans (congrArg _ (by omega)) ((a 277 (by decide)).trans c0),
    Eq.trans (congrArg _ (by omega)) ((a 278 (by decide)).trans c1),
    Eq.trans (congrArg _ (by omega)) ((a 279 (by decide)).trans c2),
    Eq.trans (congrArg _ (by omega)) ((a 280 (by decide)).trans c3),
    Eq.trans (congrArg _ (by omega)) ((b 170 (by decide)).trans e0),
    Eq.trans (congrArg _ (by omega)) ((b 171 (by decide)).trans e1),
    Eq.trans (congrArg _ (by omega)) ((b 172 (by decide)).trans e2)⟩

theorem Record.data (h : Record y j s p) (t : Nat) (l : t≤s) (q : t%17=10) :
    Data (y t) (j+↑t) p := by
  obtain ⟨a,b⟩ := h t 10 l q
  obtain ⟨c0,c1,c2,c3,_⟩ := generated p.1
  obtain ⟨_,_,_,_,e0,e1,e2,_⟩ := generated p.2
  exact ⟨⟨Eq.trans (congrArg _ (by omega)) ((a 250 (by decide)).trans c0),
    Eq.trans (congrArg _ (by omega)) ((a 251 (by decide)).trans c1),
    Eq.trans (congrArg _ (by omega)) ((a 252 (by decide)).trans c2),
    Eq.trans (congrArg _ (by omega)) ((a 253 (by decide)).trans c3)⟩,
    Eq.trans (congrArg _ (by omega)) ((b 143 (by decide)).trans e0),
    Eq.trans (congrArg _ (by omega)) ((b 144 (by decide)).trans e1),
    Eq.trans (congrArg _ (by omega)) ((b 145 (by decide)).trans e2)⟩

theorem Record.written (h : Record y j s p) (l : 27≤s) :
    Blank (y 0) (j+27) ∧ Data (y 27) (j+27) p :=
  ⟨h.old,h.data 27 l rfl⟩

theorem Record.copy (h : Record y j s p) (t : Nat) (l : t≤s) (q : t%17=12) :
    Copy (y t) (j+↑t) p.1 := by
  have a := (h t 12 l q).1
  obtain ⟨c0,c1,c2,c3,f⟩ := after p.1
  refine ⟨Eq.trans (congrArg _ (by omega)) ((a 250 (by decide)).trans c0),
    Eq.trans (congrArg _ (by omega)) ((a 251 (by decide)).trans c1),
    Eq.trans (congrArg _ (by omega)) ((a 252 (by decide)).trans c2),
    Eq.trans (congrArg _ (by omega)) ((a 253 (by decide)).trans c3),?_⟩
  intro z
  obtain ⟨e0,e1,e2⟩ := f z
  exact ⟨Eq.trans (congrArg _ (by omega)) ((a 247 (by decide)).trans e0),
    Eq.trans (congrArg _ (by omega)) ((a 248 (by decide)).trans e1),
    Eq.trans (congrArg _ (by omega)) ((a 249 (by decide)).trans e2)⟩

def Reaction (y : Motion) (k : Int) (t : Nat) (p : Pair) :=
  High (y t) k p.1 ∧ y (t+1) k=p.1 ∧ Copy (y (t+2)) (k+2) p.1 ∧
    Low (y (t+935)) k p.2 ∧ y (t+940) k=false

theorem Record.sent (h : Record y j s p) (t : Nat) (l : t+940≤s) (q : t%17=10) :
    Reaction y (j+↑t) t p := by
  have a := (h (t+1) 11 (by omega) (by omega)).1
  have b := (h (t+940) 15 l (by omega)).2
  have f := (h.data (t+935) (by omega) (by omega)).2
  have e := h.copy (t+2) (by omega) (by omega)
  rw [show j+↑(t+935)-935=j+↑t by omega] at f
  rw [show j+↑(t+2)=j+↑t+2 by omega] at e
  exact ⟨(h.data t (by omega) q).1,
    Eq.trans (congrArg _ (by omega)) ((a 249 (by decide)).trans (generated p.1).2.2.2.2.2.2.2.1),
    e,f,Eq.trans (congrArg _ (by omega)) ((b 138 (by decide)).trans
      (generated p.2).2.2.2.2.2.2.2.2)⟩

end Rule30.CyclicScan.Echo
