import Rule30.HiddenTileLoopLaunch

/-! When a command suffix repeats, the western half-row returns
with a translation. The stationary periods may be extremely large
but depend on the program alone, independently of the initial bit. -/
namespace Rule30.HiddenTile.Loop
open Diagonal.Packets

def time (n : Nat) := 48+830*n
def port (n : Nat) : Int := -17-141*↑n
def level (n : Nat) : Int := -66-971*↑n

variable {s : Program} {n k : Nat}

theorem reached (s : Program) (b : Bool) (n : Nat) :
    State (atStep s n) (port n) (carry s b n) (run (launch s b) (time n)) := by
  rw [time,run_add]
  exact (initial s b).along n

theorem determined (lt : k<n) (eq : atStep s n=atStep s k) :
    Spatial.Determined (high s) (level n) (2*time n) := by
  apply Spatial.determines (s:=time k) (d:=971*(n-k)) (by omega) (by unfold time;omega)
  intro i hi
  unfold Ground.right
  change run (launch s true) (time n) (i+↑(time n))=
    run (launch s true) (time k) (i+↑(971*(n-k))+↑(time k))
  unfold level at hi
  rw [(reached _ _ _).2 _ (by unfold time port;omega),
    (reached _ _ _).2 _ (by unfold time port;omega),eq]
  congr 1
  unfold time port
  omega

def west (s : Program) (n : Nat) := Curtain.Stream.west (high s) (level n) (2*time n)
def base (s : Program) (n : Nat) := Curtain.Stream.base (high s) (level n) (2*time n)

def code (s : Program) (n : Nat) : Encoding where
  left := west s n
  right := ⟨[false],by decide⟩
  start _ := base s n
  data v := List.ofFn fun i : Fin (40-base s n).toNat =>
    launch s (v.head?.getD false) (base s n+↑i.val)

theorem encoded (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool) :
    (code s n).row [b]=launch s b := by
  have l : base s n≤ -66 := by unfold base Curtain.Stream.base level;omega
  funext i
  rw [Encoding.row]
  dsimp only [code,List.head?_cons,Option.getD_some]
  split
  · rename_i p
    rw [west,Curtain.Stream.western (determined lt eq)]
    rw [show Curtain.Stream.base (high s) (level n) (2*time n)-1-↑(base s n-i-1).toNat=i
      by change base s n-1-_=i;omega]
    cases b
    · rw [launch,if_neg (by decide),Register.set,if_neg (by omega)]
    rfl
  rename_i p
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show base s n+↑(i-base s n).toNat=i by omega]
  rename_i q
  simp only [List.length_ofFn] at q
  rw [silentOutside _ _ _ (by omega)]
  simp [Period.read]

theorem unique (lt : k<n) (eq : atStep s n=atStep s k) (i : Int) :
    (code s n).row [false] i≠(code s n).row [true] i ↔ i=5 := by
  rw [encoded lt eq,encoded lt eq,single]

theorem along (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool) (u : Nat) :
    State (atStep s u) (port u) (carry s b u) (run ((code s n).row [b]) (time u)) := by
  rw [encoded lt eq]
  exact reached _ _ _

end Rule30.HiddenTile.Loop
