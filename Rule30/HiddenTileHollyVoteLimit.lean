import Rule30.HiddenTileHollyVoteExterior

/-! With two bad consecutive writes the hold program can lose the
bit, starting from a clean packet. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Vote

def hold : Tape := fun _ => id
def twice (n : Nat) := decide (n=3 ∨ n=4)

theorem holdTable (k : Nat) (i : Value) :
    compiler (startTape hold) k i = majority (Hub.first i) (Hub.second i) (Hub.third i) := by
  have f (n : Nat) : startTape hold n=id := by simp [startTape,hold]
  rw [compiler,f,f,f]
  rfl

theorem twoBad {x : Row} (g : Installed x (startTape hold) true twice) :
    output x twice 0=true ∧ output x twice 1=true ∧ output x twice 2=false ∧
    trace hold true 3=true := by
  let p := compiler (startTape hold)
  have a : Ready (history x twice 0) p 0 3 := g
  have u : p 0 3=true := (holdTable 0 3).trans (by decide)
  have b : Ready (history x twice 1) p 1 2 := by
    rw [history,upset,a.round.pin,u]
    exact a.round.write false
  have v : p 1 2=true := (holdTable 1 2).trans (by decide)
  have c : Ready (history x twice 2) p 2 0 := by
    rw [history,upset,b.round.pin,v]
    exact b.round.write false
  have w : p 2 0=false := (holdTable 2 0).trans (by decide)
  exact ⟨a.round.early.trans u,b.round.early.trans v,c.round.early.trans w,rfl⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Vote
