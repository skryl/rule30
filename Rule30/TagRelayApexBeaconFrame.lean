import Rule30.TagRelayApexBeaconWord

/-! Each frame has a protected prefix and a bounded unexamined suffix. The very next launch supplies its own zero delimiter. Both standard and arbitrary Finish commands satisfy this contract. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

def Frame (wide : Bool) (x : Row) (L : Nat) (i : Nibble) :=
  ∃m,7350≤m ∧ m<L ∧ L+5≤m+distanceMax wide ∧
    ∀t,t≤m → run x t sensor=tone i t

def Blank (x : Row) := ∀j,22≤j → j≤422 → run x j sensor=false

def Fits (wide : Bool) (c : Command) :=
  ∀{x y : Row} {i : Nibble},Ready x (c.tape y) i → Frame wide x c.cost i

variable {x y : Row} {r : Receiver} {n t k L : Nat} {i : Nibble} {wide : Bool}

theorem standard (g : Ready x (route r n y) i) (d : 1291≤n)
    (l : 2161+9*n<L) (h : L+5≤2161+9*n+distanceMax wide) :
    Frame wide x L i :=
  ⟨2161+9*n,by omega,l,h,fun _ a => hears g (by omega) a⟩

theorem normal (g : Ready x (route r (distance k) y) i) (h : k≤spins wide) :
    Frame wide x (period k) i := by
  apply standard g (by unfold distance;omega) (by unfold period distance;omega)
  cases wide <;> simp [spins,distanceMax,period,distance] at * <;> omega

theorem finish (f : Finish) (h : k≤spins wide) : Fits wide (f.command k) := by
  intro _ _ _ g
  exact normal (r:=reader) (y:=f.west (carry k _)) g h

theorem basic (h : k≤spins wide) : Fits wide (command k) := by
  intro _ _ _ g
  exact normal (r:=reader) (y:=supply (carry k _)) g h

theorem Frame.blank (g : Frame wide x L i) : Blank x := by
  obtain ⟨m,h,_,_,a⟩ := g
  intro j l u
  have z : ∀k : Fin 423,22≤k.val → Fixed.startup.testBit k.val=false := by decide +kernel
  rw [a _ (by omega),tone,if_neg (by omega),baseline,if_pos (by omega)]
  exact z ⟨j,by omega⟩ l

theorem Frame.length (g : Frame wide x L i) : 2109<L := by
  obtain ⟨_,_,_,_⟩ := g
  omega

theorem Frame.exact (g : Frame wide x L i) (b : Blank (run x L))
    (dense : Bool) (l : t<L) : found wide dense x t ↔ i=5 ∧ t=2109 := by
  obtain ⟨m,h,d,z,a⟩ := g
  constructor
  · intro u
    by_cases v : t+6≤m
    · apply (Fixed.unique i t).mp
      exact front u _ _ (fun _ e => a _ (by omega))
    apply False.elim
    exact gap u l (by omega) (by intro j q r;rw [run_add];exact b _ q r)
  rintro ⟨rfl,rfl⟩ j k _
  exact a _ (by have := size wide;omega)

theorem shift (wide dense : Bool) (x : Row) (t k : Nat) :
    found wide dense x (t+k) ↔ found wide dense (run x t) k := by
  unfold found
  simp only [←run_add,Nat.add_assoc]

end Rule30.TagRelay.Apex.Beacon
