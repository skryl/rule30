import Rule30.HiddenTileHollySync

/-! Clock recovery from one unphased period at Holly's stationary
sensor. Only the blank at 902 and the protected stock interval are
used. The pulse itself and everything outside the interval are free. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly.Home

abbrev Column := Nat → Bool
abbrev Block := Fin period → Bool

def slot (x : Column) (p n : Nat) :=
  x p=false ∧ ∀u,u≤n → u≠326 → x (p+63+u)=beat 0 u

def Protected (x : Column) := ∀k,slot x (period*k+902) 52117
def read (x : Column) (z : Nat) : Block := fun i => x (z+i.val)
def cycle (w : Block) (u : Nat) := w ⟨u%period,Nat.mod_lt _ (by decide)⟩
def agrees (w : Block) (d : Nat) := d<period ∧ slot (cycle w) d 18087
def flag (w : Block) (d : Nat) := !(cycle w (d+389))

variable {x y : Column} {z t p q a b : Nat}

theorem apart (h : slot x p a) (g : slot x q b)
    (l : p<q) (r : q+334≤p+a) (u : 334≤b) : False := by
  let d := q-p
  have e : p+d=q := by unfold d;omega
  have f (j : Fin 8) : beat 0 (d+(327+j.val))=beat 0 (327+j.val) := by
    rw [←h.2 _ (by omega) (by omega),←g.2 _ (by omega) (by omega)]
    congr 1;omega
  apply conflict 0 (d:=d) (by omega) f
  intro v
  have n : d-63≠326 := by
    intro s
    have k := f 0
    rw [show d=389 by omega] at k
    exact (by decide : beat 0 (389+(327+(0:Fin 8).val))≠beat 0 (327+(0:Fin 8).val)) k
  rw [←h.2 _ (by omega) n,show p+63+(d-63)=q by omega,g.1]

theorem Protected.locate (g : Protected x) (t : Nat) :
    slot x t 18087 ↔ t%period=902 := by
  constructor
  · intro h
    by_cases l : t<902
    · exact False.elim (apart h (g 0) (by omega) (by omega) (by omega))
    let k := (t-902)/period
    by_cases w : t≤period*k+902
    · unfold k period at *;omega
    by_cases u : t≤period*k+902+51783
    · exact False.elim (apart (g k) h (by omega) (by omega) (by omega))
    exact False.elim (apart h (g (k+1)) (by unfold k period at *;omega)
      (by unfold period at *;omega) (by omega))
  intro h
  have s := g (t/period)
  rw [show period*(t/period)+902=t by unfold period at *;omega] at s
  exact ⟨s.1,fun _ l => s.2 _ (by omega)⟩

theorem Protected.blank (g : Protected x) (l : t%period=902) : x t=false :=
  ((g.locate t).mpr l).1

theorem Protected.stock (g : Protected x) {u : Nat} (l : u≤52117)
    (n : u≠326) (e : t%period=965+u) : x t=beat 0 u := by
  have h := (g (t/period)).2 u l n
  rwa [show period*(t/period)+902+63+u=t by unfold period at *;omega] at h

def copy (x : Column) (z : Nat) (u : Nat) :=
  x (z+(u+period-z%period)%period)

theorem Protected.copy (g : Protected x) (z : Nat) : Protected (Dial.copy x z) := by
  intro k
  refine ⟨g.blank (by unfold period;omega),?_⟩
  intro u l n
  exact g.stock l n (by unfold period;omega)

theorem readAt (x : Column) (z d : Nat) :
    Dial.copy x z (z+d)=cycle (read x z) d := by
  dsimp only [Dial.copy,cycle,read]
  congr 1
  unfold period
  omega

theorem Protected.clock (g : Protected x) (z d : Nat) :
    agrees (read x z) d ↔ d<period ∧ (z+d)%period=902 := by
  rw [agrees,←(g.copy z).locate]
  simp only [slot,Nat.add_assoc,readAt]

theorem Protected.unique (g : Protected x) (z : Nat) :
    ∃d,agrees (read x z) d ∧ ∀u,agrees (read x z) u → u=d := by
  refine ⟨(902+period-z%period)%period,(g.clock _ _).mpr (by unfold period;omega),?_⟩
  intro d h
  rw [g.clock] at h
  unfold period at *;omega

theorem Protected.phase (g : Protected x) (h : Protected y)
    (e : read x z=read y t) : z%period=t%period := by
  obtain ⟨d,a,_⟩ := g.unique z
  have b := a
  rw [e,h.clock] at b
  rw [g.clock] at a
  unfold period at *;omega

theorem Protected.pulse (g : Protected x) {d : Nat} (h : agrees (read x z) d) {k : Nat}
    (l : z≤mark k) (u : mark k<z+period) :
    flag (read x z) d=(!x (mark k)) := by
  rw [g.clock] at h
  dsimp only [flag,cycle,read]
  rw [show z+(d+389)%period=mark k by unfold mark period at *;omega]

def high (w : Block) := ∃d,agrees w d ∧ flag w d=true

theorem Protected.test (g : Protected x) {k : Nat}
    (l : z≤mark k) (u : mark k<z+period) :
    high (read x z) ↔ x (mark k)=false := by
  constructor
  · rintro ⟨d,h,v⟩
    simpa only [g.pulse h l u,Bool.not_eq_true'] using v
  obtain ⟨d,h,_⟩ := g.unique z
  intro v
  exact ⟨d,h,by rw [g.pulse h l u,v];rfl⟩

def turn (z : Nat) := (z+(period-1292))/period

theorem window (z : Nat) : z≤mark (turn z) ∧ mark (turn z)<z+period := by
  unfold turn mark period;omega

theorem Protected.recover (g : Protected x) (z : Nat) :
    high (read x z) ↔ x (mark (turn z))=false :=
  g.test (window _).1 (window _).2

end Rule30.TagRelay.Dial
