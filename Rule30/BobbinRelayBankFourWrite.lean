import Rule30.BobbinRelayBankFourResponse

/-!
A stream of literal operands. Each request launches the OR of two
independently chosen cells to all earlier records. Each memory record
compares its own literal against every later generated request.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Write
open Pulse
set_option Elab.async false

inductive Card where
  | store (c : Bool)
  | request (a b : Bool)

open Card

def code : Card → Nat
  | store c => 0x3476180600 + c.toNat*2^23
  | request a b => 0x334c048140 + a.toNat*2^25 + b.toNat*2^19

def data : Card → Bool
  | store c => c
  | request _ _ => true

def send : Card → Bool
  | store _ => true
  | request a b => a || b

def act (c : Card) (s : State) : State := (data c,s.2)
def init (c : Card) : State := (false,send c)

theorem literal (a b c : Bool) (j : Fin 43) :
    (code (request a b)).testBit j.val =
      (if j.val=25 then a else if j.val=19 then b else (code (request false false)).testBit j.val) ∧
    (code (store c)).testBit j.val =
      (if j.val=23 then c else (code (store false)).testBit j.val) := by
  decide +revert +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem transfer (c : Card) (s : State) :
    sweep (code c) 43 (incoming s)=incoming (act c s) ∧
    sweep (code c) 43 idle=incoming (act c (init c)) := by
  rcases s with ⟨u,v⟩
  cases c <;> decide +revert +kernel

def tile (c : Card) : Tile := ⟨43,code c,act c,init c,by decide,transfer c⟩
abbrev Tape := Nat → Card
def assemble (w : Tape) : Deck := fun i => tile (w i)
def port (i : Nat) := Deck.port (assemble (fun _ => store false)) i

theorem fixed (w : Tape) (i : Nat) :
    Deck.port (assemble w) i=port i :=
  Deck.stable (assemble w) (assemble (fun _ => store false)) (fun _ => rfl) _

theorem sameTail (w v : Tape) {k : Nat} (tail : ∀ i ≥ k, w i=v i) (j : Int)
    (off : j < 3 ∨ port k ≤ j) :
    Deck.feed (assemble w) j = Deck.feed (assemble v) j := by
  apply (Deck.patch (assemble w) (assemble v) k (fun _ => rfl)
    (fun i hi => congrArg tile (tail i hi))).2
  rwa [fixed]

theorem raw {w : Tape} {x : Row} {n i : Nat} (h : Deck.Prefix (assemble w) x n)
    (le : i ≤ n) {j : Nat} (inside : j < 43) :
    x (port i+j) = (code (w i)).testBit j := by
  have l := Deck.mono (assemble w) (show i+1 ≤ n+1 by omega)
  have sep := (Deck.sep (assemble w) i).1
  rw [← fixed w i,h _ (by change Deck.port (assemble w) i + ↑(43:Nat) + 3 < _ at sep;omega)]
  exact Deck.stone (assemble w) (show i<n+1 by omega) j inside

theorem operands {w : Tape} {x : Row} {n i : Nat} (h : Deck.Prefix (assemble w) x n)
    (le : i ≤ n) {a b : Bool} (r : w i=request a b) :
    x (port i+25)=a ∧ x (port i+19)=b := by
  change x (port i+↑(25:Nat))=a ∧ x (port i+↑(19:Nat))=b
  rw [raw h le (j:=25) (by decide),raw h le (j:=19) (by decide),r]
  exact ⟨(literal a b false ⟨25,by decide⟩).1,(literal a b false ⟨19,by decide⟩).1⟩

theorem datum {w : Tape} {x : Row} {n i : Nat} (h : Deck.Prefix (assemble w) x n)
    (le : i ≤ n) {c : Bool} (r : w i=store c) : x (port i+23)=c := by
  change x (port i+↑(23:Nat))=c
  rw [raw h le (j:=23) (by decide),r]
  exact (literal false false c ⟨23,by decide⟩).2

theorem scan (w : Tape) (i d : Nat) :
    Deck.scan (assemble w) i (d+1) = (data (w i),send (w (i+d))) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Deck.scan.eq_2,if_neg (Nat.succ_ne_zero _),ih,
      show i+1+d=i+(d+1) by omega]
    rfl

theorem answer (w : Tape) {i n : Nat} (le : i ≤ n) :
    Deck.answer (assemble w) i n = (data (w i),send (w n)) := by
  rw [Deck.answer,show n+1-i=n-i+1 by omega,scan,Nat.add_sub_of_le le]

theorem broadcast {w : Tape} {x : Row} {n : Nat} (h : Deck.Prefix (assemble w) x n) :
    cell x (date n) 3=send (w n) := by
  rw [h.tap,answer w (Nat.zero_le _)]

theorem replay {w : Tape} {x : Row} {n i : Nat} (h : Deck.Prefix (assemble w) x n)
    (le : i ≤ n) :
    run x (Bus.event n i) (3+↑(Bus.event n i))=send (w i) := by
  rw [h.tape le,answer w (Nat.zero_le _)]

theorem responses {w : Tape} {x : Row} {n i j : Nat} (h : Deck.Prefix (assemble w) x n)
    (pos : 0 < i) (le : i ≤ j) (lt : j ≤ n) :
    Deck.Pins x (date j) (port i) (data (w i),send (w j)) ∧
    Deck.Pins x (Bus.event n j) (port i) (data (w i),send (w j)) := by
  rw [← fixed w i,←answer w le]
  exact ⟨(h.shrink lt).pins pos le,h.gates pos le lt⟩

theorem generated {w : Tape} {x : Row} {n i j : Nat} (h : Deck.Prefix (assemble w) x n)
    (pos : 0 < i) (le : i ≤ j) (lt : j ≤ n)
    {a b c : Bool} (s : w i=store c) (r : w j=request a b) :
    cell x (Bus.event n j) (port i-4)=
      (x (port i+23) && (x (port j+25) || x (port j+19))) := by
  rw [(responses h pos le lt).2.both,datum h (Nat.le_trans le lt) s,
    (operands h lt r).1,(operands h lt r).2,s,r]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Write
