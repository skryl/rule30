import Rule30.DoubleRelayBobbinTrackSymbols

/-! A finite alphabet determines the selector scale and a complete
list of legal requests. Neither the scale nor this list depends on
the controller input or on how long it will run. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

structure Alphabet (α : Type) where
  n : Nat
  id : α → Nat
  bound : ∀x,id x<n
  inj : ∀x y,id x=id y → x=y
  all : List α
  complete : ∀x,x∈all

namespace Alphabet
variable {α : Type} (a : Alphabet α)

def place : Sym α → Nat
  | .junk => 0
  | .guard => 1
  | .last => 2
  | .shadow x => 3+3*a.id x
  | .cell lead x => 4+3*a.id x+lead.toNat

def h := (3*a.n+2).log2+1
def B := 2^(a.h+1)

theorem half : a.B/2=2^a.h := by rw [B,Nat.pow_succ];omega

theorem base : 2≤a.B := by
  have v : 0<2^a.h := Nat.pow_pos (by decide)
  rw [B,Nat.pow_succ];omega

theorem upper (s : Sym α) : a.place s≤3*a.n+2 := by
  cases s with
  | shadow x => have := a.bound x;rw [place];omega
  | cell b x => have := a.bound x;cases b <;> simp [place] <;> omega
  | _ => simp [place] <;> omega

theorem inside (s : Sym α) : a.place s<a.B/2 := by
  rw [a.half]
  exact Nat.lt_of_le_of_lt (a.upper s) Nat.lt_log2_self

theorem positive {s : Sym α} (g : s≠.junk) : 0<a.place s := by
  cases s <;> simp_all [place] <;> omega

theorem injective (s t : Sym α) : a.place s=a.place t → s=t := by
  cases s <;> cases t
  all_goals try cases ‹Bool›
  all_goals try cases ‹Bool›
  all_goals simp [place]
  all_goals intro e
  all_goals first | omega | (apply a.inj;omega)

def symbols : List (Sym α) :=
  .junk :: .guard :: .last ::
    a.all.flatMap (fun x => [.shadow x,.cell false x,.cell true x])

theorem mem_symbols (s : Sym α) : s∈a.symbols := by
  cases s with
  | junk | guard | last => simp [symbols]
  | shadow x => simp [symbols,a.complete]
  | cell b x => cases b <;> simp [symbols,a.complete]

def lanes : List Lane := [.even,.odd,.before,.after,.stop,.rest]

theorem mem_lanes (l : Lane) : l∈lanes := by cases l <;> simp [lanes]

def slots (c : Controller α) : List (Lane × Sym α) :=
  (lanes.flatMap fun l => a.symbols.map fun s => (l,s)).filter fun p => ok c p.1 p.2

theorem mem_slots (c : Controller α) (l : Lane) (s : Sym α) :
    (l,s) ∈ a.slots c ↔ ok c l s=true := by
  rw [slots,List.mem_filter]
  exact and_iff_right (List.mem_flatMap.mpr
    ⟨l,mem_lanes l,List.mem_map.mpr ⟨s,a.mem_symbols s,rfl⟩⟩)

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
