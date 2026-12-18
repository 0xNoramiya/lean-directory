import FoundraSpendQuota
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have cursor (a : AccountView) : ∃ p, AccountView.nextCursor a state = .ok p state := by
    simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨after, afterEq⟩ := cursor authority
  have keys (p q : Ptr) : pubkeyEq p q state =
      .ok (decide (readPubkey state p = readPubkey state q)) state :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
  unfold SolanaM.runEntry entrypoint at accepted
  simp only [Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind] at accepted
  by_cases count : state.readU64 input = 2
  · simp [count, SolanaM.require, SolanaM.pure] at accepted
    simp only [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure, count] at accepted
    simp [SolanaM.require, SolanaM.pure, second, afterEq, show (2 : UInt64) - 2 = 0 from rfl, Input.skipAccounts.eq_1] at accepted
    simp only [Pure.pure, SolanaM.pure, AccountView.requireNonDup,
      AccountView.requireWritable, AccountView.isWritable, AccountView.requireSigner,
      AccountView.isSigner, AccountView.dataLen, requireKeyEq, Bind.bind, SolanaM.bind,
      rawLoadU8, rawLoadU64, SolanaM.require, keys] at accepted
    by_cases g0 : state.readU64 after = 24
    case neg => simp [g0, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g0, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g1 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
    case neg => simp [g1, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g1, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g2 : state.readU8 authority = ABI.nonDupMarker
    case neg => simp [g2, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g2, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g3 : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
    case pos => simp [g3, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g3, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g4 : state.readU8 (authority + ABI.accIsSignerOffset) = 0
    case pos => simp [g4, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g4, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g5 : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24)
    case neg => simp [g5, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g5, SolanaM.pure, SolanaM.fail, keys] at accepted
    by_cases g6 : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
    case neg => simp [g6, SolanaM.pure, SolanaM.fail, keys, Err.invalidInstructionData,
        Err.invalidAccountData, Err.missingRequiredSignature, Err.illegalOwner] at accepted
    simp [g6, SolanaM.pure, SolanaM.fail, keys] at accepted
    simp only [loadU64, rawLoadU64, UInt64.add_zero] at accepted
    by_cases op1 : state.readU64 (after + 8) = 1
    · simp only [op1, ↓reduceIte] at accepted
      have initNonzero : state.readU64 (Input.firstAccount input).dataPtr ≠ 0 := by
        rw [initialized]; decide
      have rejects := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state initNonzero
      exact (rejects.1 (congrArg Prod.fst accepted)).elim
    · simp only [op1, ↓reduceIte] at accepted
      by_cases op2 : state.readU64 (after + 8) = 2
      case neg => simp [op2, SolanaM.fail, Err.invalidInstructionData] at accepted
      simp only [op2, ↓reduceIte] at accepted
      refine ⟨g4, ?_⟩
      by_cases key : readPubkey state ((Input.firstAccount input).dataPtr + authorityOffset) =
          readPubkey state (AccountView.keyPtr authority)
      · exact key
      · have keyBad := key
        simp only [AccountView.dataPtr] at keyBad
        have init : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
        simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
          SolanaM.require, SolanaM.pure, SolanaM.fail, requireKeyEq, keys,
          init, ← UInt64.add_assoc, keyBad, key, Err.incorrectProgramId] at accepted
  · simp [count, SolanaM.require, SolanaM.fail, SolanaM.runEntry, SolanaM.bind,
      Err.invalidArgument] at accepted
