import Rule30.GridRevisitClockRailWide

/-!
One full period of the undisturbed field as seen at a fixed site.
A phase-blind predictor needs 163 consecutive observations. The
164th sample tests that prediction without knowing the phase.
-/
namespace Rule30.Grid.Revisit.ClockRail.Vertical
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000
set_option maxRecDepth 40000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}

def wave (t : Nat) := (slab t).testBit (t%713)
def cycleBits : Nat := 0x38b3212919919bb7c5bd9bd9bd8ce22e22e22e22e20a62fb971171047047051e457f57c5410b2508f3c46447955955955955928479e23223caacaacaacaac9423cf11911c870cb823828f22bf80f80f80f80fa1bd84caf4cdecdec114ee86e86f38941f41f41f437b37b37b37b37b0995e99bd9bd84d84d84d2ea76a78e884975c1d8934934ba4ba4ba4ba4bae0ec49a49a5d25d25d25d25d707624d24d2be366c26c269753d9bd9bd9bd8ce20a390e19704705317dcb88b8b3212919919919c411c11c11c11c14721c32e08e0a3223223c8afe03e13ecb757c5410b2ab22bfabfabfabfabe2a085955915fd5fd5fd5fd5f15042caac9423cf11911e457f01f41f41f41f437b09a57c6cd84d84caf4cdecdec114ee86e86e86f6136136136136134af8d9b09b09a49a49a5d4f66f614d436a78e8849749753b53b53b53b53c74424ba4ba9da9da9da9da9e3a2125d25d707624d24d2ea7b19919919919c4147928479e2322390e19704705317dcb88b88b8828c88c88c88c88f2508f3c46447955955915fc07d07d0d763e13ecb757f57f01f01f01f01f09f65babfabf80f80f80f80f84fb2dd5fd5f15042caac8afe03e86e86e86e86f6134bae0ec49a49a57c6cd84d84caf4cdecdecdec26926926926926975c1d8934934ba4ba4ba9ec66466edf16f614d436a76a7b37b37b37b37b0a6a1b53b53d9bd9bd9bd9bd85350da9da9e3a2125d25d4f63388b88b88b8828f22be2a085955928479e2322390e197047047051e556556556556457c5410b2ab22bfabfabf80fa1ba1bce2507d0d763e03e03e83e83e83e83e86bb1f01f01f41f41f41f41f435d8f80f84fb2dd5fd5fc07d0decdecdecdec269753c74424ba4bae0ec49a49a57c6cd84d84d84d2e92e92e92e92ea78e8849749753b53b53d8ce22e2cc84a466edf16f66f63323323323323376f8b7b37b19919919919919bb7c5bd9bd85350da9da9ec671047047047051e457f09f65babfabe2a085955928479e23223223c8afeafeafeafeafe13ecb757f57f01f01f01f437b37b0453ba1bce2507d07d0dd0dd0dd0dd0de71283e83e86e86e86e86e86f38941f41f435d8f80f80fa1bd84d84d84d84d2ea7b0a6a1b53b53c74424ba4bae0ec49a49a49a5d4ed4ed4ed4ed4f614d436a76a7b37b37b19c411c14c5f72e2cc84a46646711711711711716642523323388b88b88b88b8b3212919919bb7c5bd9bd8ce20a3223223223c8afe03e86bb1f01f09f65babfabe2a085955955915fc07c07c07c07c07d0d763e03e03e83e83e86f6136132bd337b0453ba1ba1bd9bd9bd9bd9bd8229dd0dd0decdecdecdecdec114ee86e86f38941f41f437b09a49a49a49a5d4f63376f8b7b37b0a6a1b53b53c74424ba4ba4ba9ecdecdecdecdec66edf16f66f6332332338828c88e43865c14c5f72e22e208e08e08e08e0a62fb97117104704704704705317dcb88b8b3212919919c4147955955955915fc07d0de71283e83e86bb1f01f09f65babfabfabf80fa0fa0fa0fa0fa1bce2507d07d0dd0dd0dec2692695f1b36132bd337b37b09b09b09b09b0995e99bd9bd84d84d84d84d84caf4cdecdec114ee86e86f6134ba4ba4ba4ba9ec6716642523323376f8b7b37b0a6a1b53b53b53d8cc8cc8cc8cc8ce2cc84a4664671171171051e5564a11e788e43865c11c14644644644644721c32e08e0a322322322322390e19704705317dcb88b8828f22bfabfabfabf80fa1bd8229dd0dd0de71283e83e86bb1f01f01f01f437437437437437b0453ba1ba1bd9bd9bd84d2e92eb83b12695f1b36136134934934934934af8d9b09b09a49a49a49a49a57c6cd84d84caf4cdecdec269753b53b53b53d8ce20a62fb9711

theorem reduced (t : Nat) : wave t=wave (t%10695) := by
  rw [wave,wave,←phase,←phase (t%10695),show t%10695%15=t%15 by omega,
      show t%10695%713=t%713 by omega]

theorem bits : ∀r : Fin 15,∀s : Fin 713,
    cycleBits.testBit (r.val+15*s.val)=(slab r.val).testBit ((r.val+15*s.val)%713) := by
  decide +kernel

theorem raw (t : Nat) : wave t=cycleBits.testBit (t%10695) := by
  let m := t%10695
  have z := bits ⟨m%15,by omega⟩ ⟨m/15,by unfold m;omega⟩
  dsimp only at z
  rw [Nat.mod_add_div,phase] at z
  rw [reduced]
  exact z.symm

def spread : Nat → Nat → Nat
  | 0,v => v
  | n+1,v => let w := spread n v; w ||| (w >>> 2^n)

def signal (v : Nat) :=
  spread 7 v ||| (spread 5 v >>> 128) ||| (spread 1 v >>> 160) ||| (v >>> 162)

def triple := cycleBits ||| (cycleBits <<< 10695) ||| (cycleBits <<< 21390)
def changes (d : Nat) := triple ^^^ (triple >>> d)

def okay (d : Nat) := d=0 ∨ signal (changes d)%2^10695=2^10695-1

theorem coverage : ∀r : Fin 15,∀s : Fin 713,
    (r.val+15*s.val=0 ∨ signal (changes (r.val+15*s.val))%2^10695=2^10695-1) := by
  decide +kernel

end Rule30.Grid.Revisit.ClockRail.Vertical
